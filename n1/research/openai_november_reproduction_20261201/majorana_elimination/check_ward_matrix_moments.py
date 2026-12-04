"""Exact primal and dual bounds for the real ordered three-clock moment data."""
from fractions import Fraction
from itertools import product
import json
from math import ceil, floor
from pathlib import Path

from sympy import Matrix, Poly, oo, symbols

from check_ward_thermal_planes import field_means
from check_ward_projected_tests import complete_orbit_tests


def entries(fields, symmetric):
    keys = [(k,s,i,j) for s in (1,-1) for k in (-1,0,1) for i,j in product('EB',repeat=2)]
    rows = []
    for field in fields:
        row = []
        for k,s,i,j in keys:
            direct = field[k,s,i,j]
            if symmetric:
                transpose = field[k,s,j,i]
                direct = tuple((a+b)/2 for a,b in zip(direct,transpose,strict=True))
            row.append(direct)
        rows.append(row)
    return keys,rows


def certify_polynomial(keys, orders, coefficients):
    physical = symbols('q')
    matrix = {(i,j):0 for i,j in product('EB',repeat=2)}
    for k,degree,value in zip(keys,orders,coefficients,strict=True):
        matrix[k[2:]] += value*physical**degree
    diagonal = matrix['E','E']
    determinant = 4*diagonal*matrix['B','B']-(matrix['E','B']+matrix['B','E'])**2
    for polynomial in (diagonal,determinant):
        exact = Poly(polynomial,physical)
        assert exact.eval(0)>0 and exact.count_roots(0,oo)==0


def model_upper(certificate, keys, orders, rows):
    allowance = Fraction(certificate['lift_error'])
    n = certificate['period']//3
    totals = certificate['probabilities']
    assert len(totals)==len(rows) and sum(totals)>0
    probabilities = [Fraction(w,sum(totals)) for w in totals]
    model = [Fraction(0) for _ in keys]
    for raw,u,v,count in certificate['atoms']:
        q = Fraction(raw)
        assert q>0 and count>0 and u*u+v*v>0
        w = Fraction(count,10**17)/(1+q**(n+2))/(u*u+v*v)
        direction = {'E':u,'B':v}
        for j,((k,s,a,b),degree) in enumerate(zip(keys,orders,strict=True)):
            model[j] += w*q**degree*direction[a]*direction[b]
    residuals = []
    for j,value in enumerate(model):
        interval = [sum(p*row[j][end if p>=0 else 1-end] for p,row in zip(probabilities,rows,strict=True)) for end in (0,1)]
        residuals.append(max(abs(x-value) for x in interval)+allowance*sum(map(abs,probabilities)))
    upper = ceil(max(residuals)*10**12)
    return upper


def check_price(certificate, fields):
    n = certificate['period']//3
    keys,rows = entries(fields,certificate['symmetric'])
    orders = [1+k if s==1 else n+1-k for k,s,i,j in keys]
    coefficients = list(certificate['price'])
    assert len(coefficients)==24 and certificate['pad']>=0
    for i,(key,order) in enumerate(zip(keys,orders,strict=True)):
        if order in (0,n+2) and key[2]==key[3]:
            coefficients[i] += certificate['pad']
    certify_polynomial(keys,orders,coefficients)

    norm = sum(map(abs,coefficients))
    allowance = Fraction(certificate['lift_error'])
    prices = [sum(c*box[int(c>0)] for c,box in zip(coefficients,row,strict=True))/norm+allowance
              for row in rows]
    assert max(prices)<0
    lower = floor(-max(prices)*10**12)

    assert min(certificate['probabilities'])>=0
    upper = model_upper(certificate,keys,orders,rows)
    print(certificate['name'],'symmetric' if certificate['symmetric'] else 'raw',
          'distance x 1e12',lower,upper,'finite atoms',len(certificate['atoms']))
    return lower,upper



def affine_price(certificate, fields):
    keys,rows = entries(fields,certificate['symmetric'])
    n = certificate['period']//3
    orders = [1+k if s==1 else n+1-k for k,s,i,j in keys]
    # The moment intervals in this system are measured in units of 10^-12.
    allowance = 10**12*Fraction(certificate['lift_error'])
    centers = Matrix([[10**12*(a+b)/2 for a,b in row] for row in rows])
    radii = Matrix([[10**12*(b-a)/2+allowance for a,b in row] for row in rows])
    columns = certificate['columns']
    count = len(rows)
    assert len(set(columns))==len(columns)==count
    inverse = centers[:,columns].inv().applyfunc(abs)
    price = Matrix(certificate['price'])
    target = -10**9*certificate['mass']*Matrix.ones(count,1)
    error = inverse*((target-centers*price).applyfunc(abs)+radii*price.applyfunc(abs))
    delta = inverse*radii[:,columns]
    contraction = max(sum(delta.row(i)) for i in range(count))
    assert contraction < 1
    corrections = error + delta*Matrix.ones(count,1)*max(error)/(1-contraction)
    cost = ceil(sum(corrections))
    protected = list(price)
    for i,(key,degree) in enumerate(zip(keys,orders,strict=True)):
        if degree in (0,n+2) and key[2]==key[3]:
            protected[i] -= cost
    certify_polynomial(keys,orders,protected)
    norm = sum(map(abs,price))+cost
    floor_distance = floor(Fraction(10**9*certificate['mass'],norm))
    upper = model_upper(certificate,keys,orders,rows)
    print(certificate['name'],'signed symmetric' if certificate['symmetric'] else 'signed raw',
          'affine distance x 1e12',floor_distance,upper)
    assert floor_distance<=upper
    return floor_distance

def complete_affine_price(certificate, fields):
    keys,rows = entries(fields,certificate['symmetric'])
    degrees = [1+k if s==1 else 13-k for k,s,i,j in keys]
    forms = complete_orbit_tests(certificate['symmetric'])
    basis = Matrix([[form.get(key,0) for form in forms] for key in keys])
    allowance = 10**12*Fraction(certificate['lift_error'])
    center = Matrix([[10**12*(lo+hi)/2 for lo,hi in row] for row in rows])
    radius = Matrix([[10**12*(hi-lo)/2+allowance for lo,hi in row] for row in rows])
    price = Matrix(certificate['price'])
    target = certificate['target']
    assert target>0
    inverse = (center*basis).inv()
    offset = inverse*(-target*Matrix.ones(8,1)-center*price)
    centered_price = price+basis*offset
    error_map = inverse.applyfunc(abs)*radius
    contraction = error_map*basis.applyfunc(abs)
    assert max(sum(contraction.row(i)) for i in range(8)) < 1
    error = (Matrix.eye(8)-contraction).inv()*error_map*centered_price.applyfunc(abs)
    assert min(error)>=0
    # The six reciprocity forms vanish on every real thermal atom.
    vanished = 0 if certificate['symmetric'] else 6
    lower_offsets = Matrix([0 if i<vanished else floor(offset[i]-error[i]) for i in range(8)])
    certify_polynomial(keys,degrees,list(price+basis*lower_offsets))
    norm = sum(centered_price.applyfunc(abs))+sum(basis.applyfunc(abs)*error)
    lower = floor(target/norm)
    upper = model_upper(certificate,keys,degrees,rows)
    assert 0<lower<=upper
    print(certificate['name'],'signed symmetric' if certificate['symmetric'] else 'signed raw',
          'affine distance x 1e12',lower,upper,'finite atoms',len(certificate['atoms']))
    return int(lower),upper


def main():
    file=Path(__file__).with_name('ward_matrix_moment_prices.json')
    q=Fraction(1,30000)
    total=Fraction(6*36**4,80)*q**6/(1-q)
    allowance=2*2*36*105*max(Fraction(103,10**27),Fraction(41,10**26),total/(1-total))
    banks = {'four origins':field_means(), 'all 36 origins':field_means(complete=True)}
    for certificate in json.loads(file.read_text()):
        assert certificate['period']==36 and Fraction(certificate['lift_error'])>=allowance
        fields = banks[certificate['name']]
        if 'target' in certificate:
            assert complete_affine_price(certificate,fields)==(certificate['lower'],certificate['upper'])
        elif 'columns' in certificate:
            assert affine_price(certificate,fields) == certificate['lower']
        else:
            bounds = check_price(certificate,fields)
            assert 0 < bounds[0] <= bounds[1]
            if 'upper' in certificate:
                assert bounds==(certificate['lower'],certificate['upper'])


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Enable certificate assertions')
    main()
