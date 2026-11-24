"""Compare arbitrary spatial/temporal twists with the exact real image formula."""
from itertools import product
import numpy as np


def check(period, time, mass, spatial, twist):
    q = np.array(spatial, dtype=float) / period
    w = np.sum(2 * np.sin(q / 2)**2)
    u = 1 + mass + w
    gs = 2 * np.arcsinh(np.sqrt(w / 2))
    fs = 2 * np.arcsinh(np.sqrt(((mass+w)**2 + np.sin(q) @ np.sin(q)) / (4*u)))
    geom = sum((4*np.sin(q[i]/2)**2 + 4*np.sin(q[j]/2)**2)
               * np.cos(q[i]/2)**2 * np.cos(q[j]/2)**2
               for i,j in ((0,1),(0,2),(1,2)))
    gm = (2*np.pi*np.arange(period) + twist) / period
    fm = (2*np.pi*np.arange(period) + np.pi - twist) / period
    gauge = geom * np.exp(1j*time*gm) / (4*np.sin(gm/2)**2+2*w)
    fermion = np.exp(1j*time*fm) / ((mass+w+2*np.sin(fm/2)**2)**2
                                    + np.sin(fm)**2 + np.sin(q)@np.sin(q))
    direct = -(gauge.mean()*(fermion*1j*np.sin(fm)).mean()
               + (gauge*1j*np.sin(gm)).mean()*fermion.mean()).real
    x = np.exp(1j*twist)
    r, s = np.exp(-period*gs), np.exp(-period*fs)
    p = (1 / ((1-r/x)*(1+s*x))).real
    cross = (x / ((1-r*x)*(1+s*x))).real
    a, b, c, d = np.exp([-time*gs,-(period-time)*gs,-time*fs,-(period-time)*fs])
    closed = geom / (4*u) * ((1/np.sinh(gs)+1/np.sinh(fs))*(a*c+b*d)*p
                            +(1/np.sinh(gs)-1/np.sinh(fs))*(a*d+b*c)*cross)
    assert p >= abs(cross)-1.e-12 and direct >= -1.e-12
    np.testing.assert_allclose(closed, direct, rtol=5.e-10, atol=5.e-14)


if __name__ == '__main__':
    nchecks = 0
    for (period,time), mass_sign, spatial, twist in product(
            ((9,3),(16,7),(32,15)), (-1,0,1),
            ((0.01,0.03,0.05),(1.7,3.1,-0.4),(2*np.pi,-4*np.pi,0)),
            (0,0.7,np.pi-0.005,np.pi,5.1)):
        check(period,time,mass_sign/period**4,spatial,twist)
        nchecks += 1
    print(f'{nchecks} twisted Wilson temporal sums agree with the image formula.')
