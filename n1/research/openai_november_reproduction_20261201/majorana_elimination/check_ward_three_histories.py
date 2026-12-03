"""Enclose extrema of with-replacement Ward determinants over every history mixture."""
from fractions import Fraction as F
from itertools import combinations
from math import ceil, floor
from pathlib import Path
import sys

sys.path.insert(0,str(Path(__file__).resolve().parent))
from check_rhmc_ward_start_mixtures import expand_runs, measurements, paired

SCALE=10**24


def candidates(matrix):
    """Vertices, open-edge roots and isolated interior critical points of all triangles."""
    n=len(matrix)
    for i in range(n):
        yield F(matrix[i][i]),(i,)
    for i,j in combinations(range(n),2):
        a=matrix[i][i]-2*matrix[i][j]+matrix[j][j]
        b=matrix[i][j]-matrix[j][j]
        if a and 0 < -F(b,a) < 1:
            yield matrix[j][j]-F(b*b,a),(i,j)
    for i,j,k in combinations(range(n),3):
        c=matrix[k][k]
        u=matrix[i][k]-c
        v=matrix[j][k]-c
        a=matrix[i][i]-c-2*u
        d=matrix[j][j]-c-2*v
        b=matrix[i][j]-c-u-v
        det=a*d-b*b
        if det<=0:
            continue  # Saddles cannot improve an extremum; flat lines reach an edge.
        x=b*v-d*u
        y=b*u-a*v
        if x>0 and y>0 and x+y<det:
            yield c+F(u*x+v*y,det),(i,j,k)


def extrema(rows, column, ratio=F(0)):
    size=len(rows)
    lower=[[0]*size for _ in rows]
    upper=[[0]*size for _ in rows]
    for i,left in enumerate(rows):
        for j in range(i+1):
            top,den=paired(left,rows[j])
            if column=='denominator':
                lo,hi=den
            else:
                sublo,subhi=sorted(ratio*x for x in den)
                lo,hi=top[0]-subhi,top[1]-sublo
            lower[i][j]=lower[j][i]=floor(lo*SCALE)
            upper[i][j]=upper[j][i]=ceil(hi*SCALE)
    # Entrywise enclosures are valid on each simplex because all probabilities are nonnegative.
    ll=list(candidates(lower)); uu=list(candidates(upper))
    small=(min(ll)[0],min(uu)[0])
    large=(max(ll)[0],max(uu)[0])
    return tuple((floor(lo),ceil(hi)) for lo,hi in (small,large))


def check_sharpness():
    pts=((3,0),(-3,3),(-3,-3))
    matrix=[[x*u+y*v-1 for u,v in pts] for x,y in pts]
    options=list(candidates(matrix))
    assert min(val for val,ids in options if len(ids)<3)==F(4,5)
    assert min(val for val,_ in options)==-1
    # Mixed determinant delta = det(c,tau) and P = det(tau,s).
    a,b=(3,5),(7,-2)
    c=(1,4)
    wedge=lambda u,v:u[0]*v[1]-u[1]*v[0]
    mu=F(-3,7)
    assert wedge(a,tuple(b[i]+mu*c[i] for i in range(2)))==wedge(a,b)-mu*wedge(c,a)


def physical_triangle(group):
    from check_rhmc_ward_first_batches import determinant
    chosen=((0,0),(2,1),(4,3))
    extracted=[measurements(group[i],36,8) for i,j in chosen]
    assert [run[1][j] for run,(i,j) in zip(extracted,chosen)]==[
        '3ddbce40983bdca0b92c1f5e3a7919736ae42447fc28173b0c39ec0b3243422e',
        '78dc79e4175523c5eb06598808bef9ee23559b876e17a69014f8ffffa69068ed',
        '538cdec1f52c583e48432dcf6fd6f1f899e039f952353ade40ad486c40b4c363']
    rows=[run[0][j] for run,(i,j) in zip(extracted,chosen)]
    mat=[[paired(x,y) for y in rows] for x in rows]
    # Pair perturbation bound proved for arbitrary positive sampling laws
    # supported on the original 2^-100 link-chord tubes.
    pad=F(1,1024*10**18)
    for i,j in combinations(range(3),2):
        m=[[floor((mat[h][k][0][0]-pad)*SCALE) for k in (i,j)] for h in (i,j)]
        assert min(x for x,_ in candidates(m))>13325*10**6

    def w(x):
        return (x,F(27,32)-x,F(5,32))

    def mixed(x,y,col):
        return tuple(sum(w(x)[i]*w(y)[j]*mat[i][j][col][k] for i in range(3) for j in range(3))
                     +(-pad if k==0 else pad) for k in (0,1))

    mid=mixed(F(15,32),F(15,32),0)
    assert mid[1]<-35239*F(1,10**18)
    for left,right,initial,margin in ((148,149,1,100714),(787,789,-1,720092)):
        a,b=F(left,1000),F(right,1000)
        la=mixed(a,a,0)
        lb=mixed(b,b,0)
        assert min(initial*z for z in la)>0 and max(initial*z for z in lb)<0
        # The quadratic on this segment is a convex combination of the
        # two endpoint values and the symmetric mixed value.
        assert all(mixed(x,y,1)[1]<-F(margin,10**18) for x,y in ((a,a),(a,b),(b,b)))

    # Barycentric cross products give the exact solution of mean(tau)=0.
    # The source-row tube bound used by check_ward_weight_sign is <2^-74.
    err=F(1,2**74)
    projected=[[(lo-err,hi+err) for lo,hi in r[1]] for r in rows]
    areas=[determinant(projected[i],projected[j]) for i,j in ((1,2),(2,0),(0,1))]
    sign=1 if areas[0][0]>0 else -1
    areas=[sorted(sign*x for x in pair) for pair in areas]
    assert all(a>0 for a,b in areas)
    denom=(sum(a for a,b in areas),sum(b for a,b in areas))
    bounds=[(floor(1000*a/denom[1]),ceil(1000*b/denom[0])) for a,b in areas]
    assert bounds==[(174,175),(543,545),(281,282)]
    weights=[(lo/(lo+sum(v[1] for j,v in enumerate(areas) if j!=i)),
              hi/(hi+sum(v[0] for j,v in enumerate(areas) if j!=i))) for i,(lo,hi) in enumerate(areas)]
    def mean_at_zero(col):
        out=[]
        for spin in range(2):
            intervals=[]
            for row,(a,b) in zip(rows,weights):
                lo,hi=row[col][spin]
                vals=[w*t for w in (a,b) for t in (lo-err,hi+err)]
                intervals.append((min(vals),max(vals)))
            out.append(tuple(map(sum,zip(*intervals))))
        return out
    transverse=determinant(mean_at_zero(0),mean_at_zero(2))
    assert F(13739,10**18)<transverse[0]<=transverse[1]<F(13964,10**18)
    assert sign==-1 and F(2583124,10**18)<denom[0]<=denom[1]<F(2583415,10**18)
    print('Mixing-row zero, weights in thousandths',bounds,'transverse determinant certified')
    verify_image_square(rows, err, mean_at_zero(0), mean_at_zero(2))

    # Synthetic fixture requiring four histories for ratio and denominator margin.
    pts=((F(1,2),0,0),(0,F(1,2),0),(0,0,F(1,2)),(-F(1,2),-F(1,2),-F(1,2)))
    for a,x,z in pts:
        tau=(1+a,x);c=(-x,a-1);current=(0,z)
        assert c[0]*tau[1]-c[1]*tau[0]==1-a*a-x*x
        assert tau[0]*current[1]-tau[1]*current[0]==(1+a)*z
    assert all(sum(p[i] for p in pts)==0 for i in range(3))


def verify_image_square(rows, error, mass_at_zero, current_at_zero):
    """Bound the linear and quadratic terms on a rational weight parallelogram."""
    from check_winding_origins import add, determinant, difference, times

    # A unit displacement in one test coordinate changes all three probabilities.
    # Each column sums to zero. The entries are fixed rational numbers.
    directions = ((52832, -68626, 15794), (-10858, 13575, -2717))
    slopes = []
    for column in directions:
        assert sum(column) == 0
        channel_slopes = []
        for channel in range(3):
            spins = []
            for spin in range(2):
                terms = []
                for weight, row in zip(column, rows, strict=True):
                    lo, hi = row[channel][spin]
                    terms.append(times((lo-error, hi+error), (F(weight,10**9),)*2))
                spins.append(tuple(map(sum, zip(*terms))))
            channel_slopes.append(spins)
        slopes.append(channel_slopes)
    radius = 128
    assert all(radius*sum(abs(col[j]) for col in directions) < 174*10**6
               for j in range(3))

    for output, (left, right) in enumerate(((1, 2), (0, 1))):
        linear_error = F(0)
        for j, slope in enumerate(slopes):
            linear = (determinant(slope[1], current_at_zero) if output == 0 else
                      determinant(mass_at_zero, slope[1]))
            linear = difference(times(linear, (10**18,)*2), (int(output==j),)*2)
            linear_error += max(map(abs, linear))
        u, v = slopes
        quadratic = (determinant(u[left], u[right]), determinant(v[left], v[right]),
                     add(determinant(u[left], v[right]), determinant(v[left], u[right])))
        curvature = 10**18 * sum(max(map(abs, term)) for term in quadratic)
        displacement = radius*linear_error + radius**2*curvature
        print('square: component, upper error in thousandths', output, ceil(1000*displacement))
        assert displacement < radius - 72


def archived():
    check_sharpness()
    runs=list(expand_runs())
    for n,batches,nchains in ((36,8,8),(42,1,6),(48,2,4)):
        group=sorted((r for r in runs if r['period']==n),key=lambda r:r['chain'])
        assert len(group)==nchains
        if n==36:
            physical_triangle(group)
        pool=[row for r in group for row in measurements(r,n,batches)[0]]
        print(n,len(pool))
        for col in ('numerator','denominator'):
            print(col,extrema(pool,col))


if __name__=='__main__':
    archived()
