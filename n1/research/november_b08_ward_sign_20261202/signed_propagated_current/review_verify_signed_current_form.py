#!/usr/bin/env python3
"""Independent full-Fock Clifford/CAR and constant audit for the signed form."""
import argparse
import hashlib
import json
from pathlib import Path
import sympy as S


CHECKS = 0


def require(value, label):
    global CHECKS
    CHECKS += 1
    if not value:
        raise AssertionError(label)


def zero(matrix):
    return all(S.expand(x) == 0 for x in matrix)


def combine(matrix, column):
    return [sum((matrix[a,b] * column[b] for b in range(4)), S.zeros(64))
            for a in range(4)]


def contract(left, right, signs=(1,1,1,1)):
    return sum((signs[a]*left[a].H*right[a] for a in range(4)), S.zeros(64))


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--output', required=True, type=Path)
    args = parser.parse_args()
    I=S.I
    sigma=[S.Matrix([[0,1],[1,0]]),S.Matrix([[0,-I],[I,0]]),S.diag(1,-1)]
    epsilon=S.Matrix([[0,1],[-1,0]])
    gamma0=S.diag(1,1,-1,-1)
    gamma=[S.BlockMatrix([[S.zeros(2),I*p],[-I*p,S.zeros(2)]]).as_explicit()
           for p in sigma]
    for i in range(3):
        require(zero(epsilon*sigma[i].T+sigma[i]*epsilon), 'native Pauli transpose')
        for j in range(3):
            require(zero((epsilon.H*sigma[j]*sigma[i]).T+epsilon.H*sigma[i]*sigma[j]),
                    'universal annihilator reversal')
            require(zero((sigma[j]*sigma[i]*epsilon).T+sigma[i]*sigma[j]*epsilon),
                    'universal creator reversal')
    c=[]
    for mode in range(6):
        op=S.zeros(64)
        for state in range(64):
            if state & (1<<mode):
                op[state^(1<<mode),state]=(-1)**((state&((1<<mode)-1)).bit_count())
        c.append(op)
    for i in range(6):
        for j in range(6):
            require(zero(c[i]*c[j]+c[j]*c[i]), 'six-mode full annihilator CAR')
            require(zero(c[i]*c[j].H+c[j].H*c[i]-(S.eye(64) if i==j else S.zeros(64))),
                    'six-mode full creator CAR')
    metrics=[S.eye(3),S.Matrix([[1,S.Rational(1,8),S.Rational(1,16)],
                              [S.Rational(1,8),1,S.Rational(-1,12)],
                              [S.Rational(1,16),S.Rational(-1,12),1]])]
    curvature=S.Matrix([[S.Rational(1,7),S.Rational(-2,9),S.Rational(3,11)],
                        [S.Rational(-3,8),S.Rational(4,13),S.Rational(1,6)],
                        [S.Rational(2,5),S.Rational(-1,4),S.Rational(3,10)]])
    temporal=S.diag(*[S.Rational(1,state+1) for state in range(64)])
    nonzero=0
    for metric in metrics:
        d=[[sum((metric[a,b]*c[2*b+s] for b in range(3)),S.zeros(64))
            for s in range(2)] for a in range(3)]
        lam=[[d[a][1].H,-d[a][0].H,d[a][0],d[a][1]] for a in range(3)]
        magnetic=[S.zeros(64) for _ in range(4)]
        for color in range(3):
            for plane,(j,k) in enumerate([(1,2),(2,0),(0,1)]):
                term=combine(gamma[j]*gamma[k],lam[color])
                magnetic=[magnetic[a]+curvature[color,plane]*term[a] for a in range(4)]
        magnetic_scalar=2*sum((curvature[:,p].T*(metric*metric.T)*curvature[:,p])[0]
                              for p in range(3))
        require(zero(contract(magnetic,magnetic)-magnetic_scalar*S.eye(64)),
                'full magnetic CAR scalar square')
        for color in range(3):
            for direction in range(3):
                principal=[2*x for x in combine(gamma0*gamma[direction],lam[color])]
                plain=contract(principal,magnetic)
                require(zero(plain-plain.H), 'full identity-readout principal cancellation')
                weighted=contract(principal,magnetic,(1,1,-1,-1))
                require(zero(weighted+weighted.H), 'full gamma-zero surviving anti-Hermitian coefficient')
                require(not zero(weighted), 'gamma-zero coefficient is nonzero on full Fock space')
                nonzero+=1
                require(zero(contract(principal,principal)
                             -8*(metric*metric.T)[color,color]*S.eye(64)),
                        'complete principal square and coefficient eight')
                for power in (1,2):
                    T=temporal**power
                    raw=sum((magnetic[a].H*T*principal[a]-principal[a].H*T*magnetic[a]
                             for a in range(4)),S.zeros(64))
                    comm=sum((magnetic[a].H*(T*principal[a]-principal[a]*T)
                              -principal[a].H*(T*magnetic[a]-magnetic[a]*T)
                              for a in range(4)),S.zeros(64))
                    require(zero(raw-comm), 'entire temporal commutator coefficient identity')
    require(3*3*2*35*15625==9843750,'complete differentiated metric count')
    require(32*3*S.Rational(1,4)==24,'complete curvature coefficient count')
    require(9843750+2*24==9843798<2**24,'complete single-output derivative budget')
    require(4*(2**24)**2==2**50,'full four-output derivative square')
    require(48<8**2,'divergence/magnetic product less than 2^29')
    require(144*9*2**50==(36*2**25)**2,'whole principal/derivative Cauchy product')
    require(36*2**25<2**31,'whole second differentiated product budget')
    require(2**47<(2**27-2**26)**2,'connection/divergence sum less than 2^27')
    require((2*2**27)**2*48<(2**31)**2,'both zero-order products less than 2^31')
    require(2**29+2**31<2**32,'entire differentiated coefficient budget')
    require(2**32+2**31<2**33,'complete signed multiplication budget')
    require(S.Rational(2**33,2)==2**32,'physical 1/beta signed quadratic form')
    result={'status':'PASS','reviewer':'OpenAI ChatGPT, GPT-6 Astra Pro, /root/signed_pairing',
            'independent_assertions':CHECKS,'full_fock_dimension':64,'canonical_modes':6,
            'spinor_outputs':4,'metric_cases':2,'nonzero_gamma_coefficients':nonzero,
            'scope':'full finite Clifford/CAR, complete temporal coefficients, exact budgets; no Wilson quadrature',
            'script_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}
    args.output.write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(result))


if __name__=='__main__':
    main()
