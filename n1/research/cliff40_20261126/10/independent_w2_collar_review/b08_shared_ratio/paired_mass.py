from fractions import Fraction as F
import itertools,json,sys
from statistics import mean
from replay_contrast import validate,means,metrics,sgn

def snap(ch,mi,p,a,b):
    return [v for row in means(ch,mi,p,a,b) for v in row]

def wedge_from(c,t): return metrics([c[:2],c[2:4],c[4:]],[t[:2],t[2:4],t[4:]])[0]
def bound(v): return [min(v),max(v)]
def covariance(a,b):
    return mean(x*y for x,y in zip(a,b))-mean(a)*mean(b)
def result(path):
    raw,sha=validate(path)
    output=[]
    dm=F(1,5184)
    for s in (819000,819002):
        for a,b in ((1,147),(148,294)):
            x=[[snap(raw[c],i,2,a,b) for i in range(3)] for c in (s,s+1)]
            cscale=max(abs(f[k]) for chain in x for f in chain for k in (0,1))
            tscale=max(abs(f[k]) for chain in x for f in chain for k in (2,3))
            K=cscale*tscale
            by_mass=[[wedge_from(x[u][i],x[v][i])/K for u,v in itertools.product(range(2),repeat=2)] for i in range(3)]
            differences=[]
            for i,j in ((0,1),(1,2),(0,2)):
                dx=(j-i)*dm*8
                paired=[(n-o)/dx for n,o in zip(by_mass[j],by_mass[i])]
                unpaired=[(n-o)/dx for n,o in itertools.product(by_mass[j],by_mass[i])]
                mean_cross=(paired[1]+paired[2])/2
                assert min(unpaired)<=min(paired)<=max(paired)<=max(unpaired)
                differences.append(dict(mass_idx=[i,j],paired=bound(paired),unpaired=bound(unpaired),cross=mean_cross))
            cov=[]
            for c in (s,s+1):
                rows=raw[c]
                pair=[[F(rows[i]['signed_channels'][j][2][0][0])/cscale for i in range(a,b+1)] for j in (0,2)]
                allvar=[covariance(y,y) for y in pair]
                cp=covariance(*pair)
                assert cp*cp<=allvar[0]*allvar[1]
                ev=allvar[0]+allvar[1]-2*cp
                assert ev==covariance(*[[y-x for x,y in zip(*pair)]]*2)
                cov.append(dict(seed=c,covariance=cp,var_paired=ev,var_uncorrelated=sum(allvar),reduced=ev<sum(allvar)))
            output.append(dict(seeds=[s,s+1],window=[a,b],masses=raw[s][0]['masses'],normalized_den_bounds=[bound(z) for z in by_mass],normalized_slope=differences,chi1_cov=cov))
    return dict(digest=sha,blocks=output)
if __name__=='__main__':
    print(json.dumps(result(sys.argv[1]),indent=2,default=str))

