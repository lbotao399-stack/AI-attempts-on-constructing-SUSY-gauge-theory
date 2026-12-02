"""Directed interval checks for the complex envelopes in the Gauss error proof."""
from itertools import product
from mpmath import iv


def cosh(x):return (iv.exp(x)+iv.exp(-x))/2


def sinh(x):return (iv.exp(x)-iv.exp(-x))/2


def main():
    iv.dps=40
    assert iv.mpf(float.fromhex('0x1.921fb54442d18p+1')) < iv.pi < iv.mpf(float.fromhex('0x1.921fb54442d19p+1'))
    real_spatial=iv.mpf('3.54')
    imag_spatial=iv.mpf('2.05')
    imag_time=iv.mpf('1.18')
    for small_disk in (False,True):
        chi=iv.mpf(0)
        log_density=iv.mpf(0)
        for mode in product(range(-2,3),repeat=3):
            if not any(mode):continue
            lower=iv.mpf(0)
            for n in mode:
                if n:
                    shift=iv.mpf('.6') if small_disk else (real_spatial if n<0 else iv.mpf('.4'))
                    lower+=(iv.mpf('6.28')*abs(n)-shift)**2
            value=iv.exp(imag_time-iv.sqrt(lower-imag_spatial**2))
            assert value < iv.mpf('.54')
            chi+=value
            log_density+=4*iv.log((1+value)/(1-value))
        # Re q>=6k-5.6; after k=3 use (4/3)^2*exp(-6) as geometric ratio.
        tail=26*9*iv.exp(imag_time+iv.mpf('5.6')-18)/(1-iv.mpf(16)/9*iv.exp(-6))
        chi+=tail
        assert log_density+12*tail < 19
        assert chi < iv.mpf('2.25')
    assert iv.exp(19)<2*10**8
    # sinhc lower on the needed complex strip; sin y / y decreases on [0,pi].
    assert iv.sin(iv.mpf('2.8'))/iv.mpf('2.8') > iv.mpf('.1')
    q=iv.mpf('6.6')
    assert (3*real_spatial**2+imag_spatial**2) < q*q
    H=1+2*cosh(imag_time)*960
    B=iv.mpf(0)
    for k in range(1,8):
        B+=iv.mpf(k**7)/50**k
    B+=iv.mpf(8**7)/50**8/(1-(iv.mpf(9)/8)**7/50)
    B*=iv.mpf('1.2e11')
    assert B < iv.mpf('1e11')
    central=2*q*cosh(q/3)*sinh(q)*(cosh(q)+cosh(imag_time))*960**3
    lift=(q**4+q**4)/8
    maximum=128/iv.pi*64*iv.mpf(4)/9*iv.exp(19)/16*(H**2*B+(lift+770)*central)
    assert maximum < iv.mpf('2e29')
    assert 32*iv.mpf('2e29')/2**128 < iv.mpf('.00000002')
    # Unit-ball subtraction and the complete marked spin in the same four sectors.
    unweighted=sum(iv.mpf(k**3)/50**k for k in range(1,8))
    unweighted+=iv.mpf(8**3)/50**8/(1-(iv.mpf(9)/8)**3/50)
    unweighted*=26*180*18*iv.exp(iv.mpf(2)*iv.mpf('5.6')/3)
    assert unweighted < 83000
    scale=128/iv.pi*64*iv.exp(19)/16
    vacuum=scale*H**2
    marked=scale*(H**2+(iv.mpf(4)/3)*(H**2*unweighted+central))/3
    pole=128/iv.pi*64*16/(iv.mpf(55)/64)**2
    cap=128/iv.pi**2*3/(iv.mpf(55)/64)**2
    assert max(vacuum,marked)+pole+cap < iv.mpf('2e29')
    log4=iv.log(4)
    assert iv.mpf(float.fromhex('0x1.62e42fefa39efp+0')) < log4 < iv.mpf(float.fromhex('0x1.62e42fefa39f0p+0'))
    print('Complex Gauss error below 2/100000000 at order 64.')


if __name__=='__main__':main()
