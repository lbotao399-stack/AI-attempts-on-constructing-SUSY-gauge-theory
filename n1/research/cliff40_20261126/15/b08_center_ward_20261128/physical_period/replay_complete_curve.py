"""Mass-cap intervals for a complete translation orbit, with its field digest."""
import argparse
from fractions import Fraction as F
from pathlib import Path

from replay_center_root import center_probability, field_identity
from replay_mass_curve import add, evaluate, read_curves, ward


def mean_curve(curves):
    # All translates share the same mass argument. Average coefficients before
    # interval evaluation to retain cancellations in each polynomial degree.
    counts={len(coeff) for coeff,_,_ in curves}
    assert len(counts)==1
    count=len(curves)
    coeff=[]
    for degree in zip(*(c[0] for c in curves),strict=True):
        coeff.append([(sum(v[0] for v in row)/count,sum(v[1] for v in row)/count)
                      for row in zip(*degree,strict=True)])
    errors,slopes=([sum(v)/count for v in zip(*(c[i] for c in curves),strict=True)]
                   for i in (1,2))
    return coeff,errors,slopes


def check(path,center):
    origins=range(36)
    digest=field_identity(path,origins)
    fields=center.read_text().split()
    assert fields[:5]==['center','36','16000320','0','8']
    record=dict(zip(fields[5::2],fields[6::2],strict=True))
    assert digest==record['untranslated_sha256']
    p=center_probability(F(float.fromhex(record['cube_pair'])))
    assert p<F(3,10**23)
    curves=read_curves(path,require_digest=True)
    complete=mean_curve([curves[36,16000320,0,8,i] for i in origins])
    # The first radius covers center averaging and open-tube perturbations.
    # The second covers a terminal class-bit observation at the point source.
    radius=F(1,2**40)+F(1,2**50)
    pairs=[]
    for j in range(32):
        cell=(F(j,16)-1,F(j+1,16)-1)
        rows=[add(v,(-radius,radius)) for v in evaluate(complete,cell)]
        pairs.append(ward(rows))
    for num,den in pairs:
        assert -F(916,10**18)<num[0]<=num[1]<-F(890,10**18)
        assert -F(2601,10**18)<den[0]<=den[1]<-F(2573,10**18)
        # The least absolute quotient uses the numerator nearest zero
        # and the denominator furthest from zero.
        assert num[1]/den[0]>F(17,50) and num[0]/den[1]<F(9,25)
    print('36 translations, every center lift and all 32 mass cells passed.')
    print('P in (-916,-890)*10^-18, denominator in (-2601,-2573)*10^-18, ratio in (17/50,9/25).')


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('archive',type=Path)
    parser.add_argument('center_record',type=Path)
    args=parser.parse_args()
    check(args.archive,args.center_record)
