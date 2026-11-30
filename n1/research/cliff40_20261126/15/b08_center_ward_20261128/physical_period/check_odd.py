"""Compare the odd-period stencil against a direct sparse Wilson matrix."""
import argparse
import os
from pathlib import Path
import subprocess
import sys
import tempfile

import numpy as np
from scipy.sparse import bsr_matrix
from scipy.sparse.linalg import splu, spsolve


def wilson_matrix(walk, rot, projectors, mass):
    volume=walk.shape[1]
    blocks=[]
    columns=[]
    for site in range(volume):
        blocks.append((4+mass)*np.eye(12))
        columns.append(site)
        for d in range(8):
            blocks.append(-np.kron(projectors[d],rot[d,site]))
            columns.append(walk[d,site])
    return bsr_matrix((np.array(blocks),np.array(columns),np.arange(0,9*(volume+1),9)),
                      shape=(12*volume,12*volume)).tocsc()


def check_reflection(links, geo, field, gamma, projectors, mass, original):
    from wilson_gauge import curvature
    from ward_sample import shifts

    coords=geo[0].copy()
    n=int(coords[:,0].max()+1)
    volume=len(coords)
    seam=np.where(coords[:,0]==0, 1, -1)
    coords[:,0]=(-coords[:,0])%n
    mirror=np.ravel_multi_index(coords.T,(n,)*4)
    coords[:,0]=(coords[:,0]-1)%n
    before_mirror=np.ravel_multi_index(coords.T,(n,)*4)
    reflected=links[mirror].copy()
    reflected[:,0]=links[before_mirror,0]*np.array([1,-1,-1,-1])
    reflected_field,_=curvature(reflected,geo)
    expected=field[mirror].copy()
    expected[:,:3]*=-1
    np.testing.assert_allclose(reflected_field,expected,rtol=0,atol=2e-12)

    gamma5=gamma[0]@gamma[1]@gamma[2]@gamma[3]
    local=np.kron(gamma5@gamma[0],np.eye(3))
    indices=np.arange(volume+1)
    transform=bsr_matrix((seam[:,None,None]*local,mirror,indices),shape=original.shape).tocsc()
    conjugation=bsr_matrix((np.broadcast_to(np.kron(gamma5,np.eye(3)),(volume,12,12)),
                            np.arange(volume),indices),shape=original.shape).tocsc()
    walk,rot=shifts(reflected,geo)
    direct=wilson_matrix(walk,rot,projectors,mass)
    for difference in (direct-transform@original@transform.getH(),
                       original.getH()-conjugation@original@conjugation.getH()):
        assert not difference.nnz or np.max(np.abs(difference.data))<2e-12
    pair = complete_planes(original, field, geo[0], gamma[0])
    mirrored = complete_planes(direct, reflected_field, geo[0], gamma[0])
    np.testing.assert_allclose(mirrored, pair.conjugate().swapaxes(-1,-2), rtol=0,atol=2e-11)
    np.testing.assert_allclose(pair.imag, 0, rtol=0,atol=2e-11)
    check_matsubara(pair, mirrored, field, mass)


def check_matsubara(pair, mirrored, field, mass):
    # At period three the three worker lags are precisely 0, 1, 2.
    n = len(pair)
    assert n==3
    contact = 2*np.diag([np.mean(np.sum(field[:,block,:]**2,axis=(1,2)))
                         for block in (slice(0,3),slice(3,6))])
    for j in range(n):
        p = (2*j+1)*np.pi/n
        phase = np.exp(-1j*p*np.arange(n))
        minus,plus = np.einsum("t,tsxy->sxy",phase,pair)
        np.testing.assert_allclose(minus,-plus.conj().T,rtol=0,atol=2e-11)
        if mass>0:
            for value in (plus,-minus):
                spectrum = np.linalg.eigvalsh((value+value.conj().T)/2-contact/(8+mass))
                assert spectrum.min()>-2e-11, spectrum
        # Mix with the reflected orbit before reconstructing either independent product.
        minus,plus = np.einsum("t,tsxy->sxy",phase,(pair+mirrored)/2)
        h,ef,f = plus.sum(), plus[0].sum(), plus[0,0]-plus[1,1]
        dp,dm = 1j*np.sin(p)*plus.sum(),1j*np.sin(p)*minus.sum()
        tp,tm = 2j*np.sin(p)*plus[0].sum(),2j*np.sin(p)*minus[0].sum()
        c1,c2 = plus.sum()-minus.sum(),plus.sum()+minus.sum()
        tau1,tau2 = (tp+tm)/2,(tp-tm)/2
        s1,s2 = dp+dm-2*tau1,dp-dm-2*tau2
        np.testing.assert_allclose(
            [c1*(s2+2*tau2)-c2*(s1+2*tau1),c1*tau2-c2*tau1,s2*tau1-s1*tau2],
            [4j*np.sin(p)*abs(h)**2,4j*np.sin(p)*(h.conjugate()*ef).real,
             -2j*np.sin(p)**2*(h.conjugate()*f).imag],rtol=0,atol=2e-10)


def complete_planes(matrix, field, coordinates, gamma0):
    from ward_sample import BIVECTOR

    n = int(coordinates[:,0].max()+1)
    times = coordinates[:,0]
    blades = [np.einsum("xpi,pdb->xdib", field[:,planes], BIVECTOR[planes])
              for planes in (slice(0,3),slice(3,6))]
    inverse = splu(matrix)
    result = np.zeros((3,2,2,2),dtype=complex)
    for origin in range(n):
        src = np.concatenate(blades, axis=-1)/n**3
        src[times!=origin] = 0
        solved = inverse.solve(src.reshape(-1,8)).reshape(-1,4,3,8)
        for shift in (-1,0,1):
            turns, target = divmod(origin+n//3+shift,n)
            sink = times==target
            for group,blade in enumerate(blades):
                projected = -(-1)**turns*np.einsum("xaib,xbid->ad",blade[sink],solved[sink])
                for source,column in enumerate(np.hsplit(projected,2)):
                    for block,sigma in enumerate((-1,1)):
                        result[shift+1,block,group,source] += np.trace((gamma0+sigma*np.eye(4))@column)/(2*n)
    return result


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("reference", type=Path, help="Pinned ward_ensemble source directory")
    parser.add_argument("binary", type=Path)
    args = parser.parse_args()
    sys.path.insert(0, str(args.reference.resolve()))
    from wilson_gauge import curvature
    from ward_sample import BIVECTOR, GAMMA, PROJECTORS, shifts, sink_rows

    n = 3
    coords = np.indices((n,) * 4).reshape(4, -1).T
    index = np.arange(n**4).reshape((n,) * 4)
    geo = (coords, *[np.stack([np.roll(index, shift, axis=mu).ravel()
                               for mu in range(4)], axis=1) for shift in (-1,1)])
    with tempfile.TemporaryDirectory() as directory:
        path = Path(directory) / "links"
        run = subprocess.run([str(args.binary.resolve()), "3", "555", "0", "1",
                              "0.00038580246913580245,-0.00038580246913580245", "1e-12", "768", str(path)],
                             check=True, capture_output=True, text=True,
                             env={**os.environ, "WARD_PLANE_GRAM":"1", "WARD_SPATIAL_GAP":"1"})
        links = np.fromfile(path).reshape((n,)*4+(4,4)).transpose(3,2,1,0,4,5).reshape(-1,4,4)
    walk, rot = shifts(links, geo)
    field, _ = curvature(links, geo)
    electric = np.einsum("xpi,pdb->xdib", field[:,:3], BIVECTOR[:3])
    magnetic = np.einsum("xpi,pdb->xdib", field[:,3:], BIVECTOR[3:])
    sources = np.concatenate((electric, magnetic), axis=-1) / n**3
    sources[coords[:,0] != 0] = 0
    for m in (1/2592, -1/2592):
        matrix = wilson_matrix(walk,rot,PROJECTORS,m)
        check_reflection(links,geo,field,GAMMA,PROJECTORS,m,matrix)
        resolved = spsolve(matrix, sources.reshape(-1,8)).reshape(-1,4,3,8)
        sector_solutions = {"E": resolved[:,:,:,:4], "B": resolved[:,:,:,4:]}
        solution = sector_solutions["E"] + sector_solutions["B"]
        values = []
        for j, row in enumerate(sink_rows(field)):
            matrix_element = np.zeros((4,4), dtype=complex)
            for time, weight in ([(1,1)] if not j else [(2,.5),(0,-.5)]):
                sl = coords[:,0] == time
                matrix_element -= weight*np.einsum("xaib,xbid->ad",row[sl],solution[sl])
            values.append([np.trace(matrix_element), np.trace(GAMMA[0]@matrix_element)])
        rows = [s.split() for s in run.stdout.splitlines() if s.startswith("row ") and float(s.split()[1])==m]
        measured = np.array([[float(r[3])+1j*float(r[5]),float(r[4])+1j*float(r[6])] for r in rows])
        assert measured.shape == (3,2)
        np.testing.assert_allclose(measured,values,rtol=0,atol=2e-10)
        plane_rows = [s.split() for s in run.stdout.splitlines()
                      if s.startswith("plane_gram ") and float(s.split()[1]) == m]
        measured_planes = {(int(r[2]), int(r[3]), r[4], r[5]): complex(float(r[6]), float(r[7]))
                           for r in plane_rows}
        assert len(plane_rows) == len(measured_planes) == 24
        certified_planes = {(int(r[2]), int(r[3]), r[4], r[5]): [float.fromhex(v) for v in r[6:]]
                            for line in run.stdout.splitlines() if line.startswith("cert_plane_gram ")
                            for r in [line.split()] if float(r[1]) == m}
        assert len(certified_planes) == 24
        for shift in (-1, 0, 1):
            sl = coords[:,0] == n//3+shift
            for sink, blade in (("E", electric), ("B", magnetic)):
                for source, solved in sector_solutions.items():
                    contraction = -np.einsum("xaib,xbid->ad", blade[sl], solved[sl])
                    for sigma in (-1, 1):
                        expected = np.trace(((GAMMA[0]+sigma*np.eye(4))/2)@contraction)
                        observed = measured_planes[shift, sigma, sink, source]
                        np.testing.assert_allclose(observed, expected, rtol=0, atol=2e-10)
                        lo,hi,il,ih = certified_planes[shift,sigma,sink,source]
                        assert lo <= expected.real <= hi and il <= expected.imag <= ih
        for sigma in (-1, 1):
            def sink_sum(shift, plane):
                return sum(measured_planes[shift, sigma, plane, source] for source in ("E","B"))
            total = sink_sum(0,"E")+sink_sum(0,"B")
            electric_difference = sink_sum(1,"E")-sink_sum(-1,"E")
            magnetic_difference = sink_sum(1,"B")-sink_sum(-1,"B")
            rebuilt = (2*total, electric_difference, magnetic_difference-electric_difference)
            published = (measured[0,1]+sigma*measured[0,0],
                         measured[1,0]+sigma*measured[1,1], measured[2,0]+sigma*measured[2,1])
            np.testing.assert_allclose(rebuilt, published, rtol=0, atol=2e-10)
    print("Twelve original and 48 certified plane entries match sparse solves. The complete directed orbit obeys reflection and gamma5 conjugation at both masses.")


if __name__ == "__main__":
    main()
