#!/usr/bin/env python3
"""Exact finite checks for the complete terminal-kernel chart.

This reconstructs every actual 81-path mean on the full 3^4 torus.
It does not prove the inherited signed-flat theorem or analytic uniformity.
"""
from fractions import Fraction
from itertools import product
from pathlib import Path
import argparse
import hashlib
import json

F = Fraction
ONE = (F(1), F(0), F(0), F(0))
ZERO = (F(0), F(0), F(0), F(0))

def multiply(left, right):
    a,b,c,d = left
    e,f,g,h = right
    # a I + i (b sigma_1 + c sigma_2 + d sigma_3).
    return (a*e-b*f-c*g-d*h,
            a*f+b*e-c*h+d*g,
            a*g+c*e-d*f+b*h,
            a*h+d*e-b*g+c*f)

def conjugate(q):
    return (q[0], -q[1], -q[2], -q[3])

def add(left, right):
    return tuple(a+b for a,b in zip(left,right))

def scale(q, scalar):
    return tuple(scalar*a for a in q)

def complex_add(left,right):
    return (left[0]+right[0],left[1]+right[1])

def complex_multiply(left,right):
    return (left[0]*right[0]-left[1]*right[1],
            left[0]*right[1]+left[1]*right[0])

def as_matrix(q):
    a,b,c,d=q
    return (((a,d),(c,b)),((-c,b),(a,-d)))

def matrix_multiply(left,right):
    return tuple(tuple(complex_add(complex_multiply(left[i][0],right[0][j]),
                                   complex_multiply(left[i][1],right[1][j]))
                       for j in range(2)) for i in range(2))

def matrix_add(left,right):
    return tuple(tuple(complex_add(left[i][j],right[i][j]) for j in range(2))
                 for i in range(2))

def matrix_scale(matrix,scalar):
    return tuple(tuple((scalar*matrix[i][j][0],scalar*matrix[i][j][1])
                       for j in range(2)) for i in range(2))

def dagger(matrix):
    return tuple(tuple((matrix[j][i][0],-matrix[j][i][1]) for j in range(2))
                 for i in range(2))

PALETTE = [
    ONE, (F(0),F(1),F(0),F(0)), (F(0),F(0),F(1),F(0)),
    (F(0),F(0),F(0),F(1)),
    (F(1,2),F(1,2),F(1,2),F(1,2)),
    (F(1,3),F(2,3),F(2,3),F(0)),
    (F(1,5),F(2,5),F(2,5),F(4,5)),
    (F(2,3),F(1,3),F(0),F(2,3)),
]
for q in PALETTE:
    assert sum(x*x for x in q)==1
    assert multiply(q,conjugate(q))==ONE
    assert as_matrix(multiply(q,q))==matrix_multiply(as_matrix(q),as_matrix(q))

def field(seed):
    answer={}
    for position in product(range(3),repeat=4):
        for mu in range(4):
            number=seed+3*mu+sum((i+1)*(x+1)**2 for i,x in enumerate(position))
            number += (seed+1)*(position[(mu+1)%4]+1)*(position[(mu+2)%4]+1)
            answer[(position,mu)]=PALETTE[number%len(PALETTE)]
    return answer

def path_word(offset,mu):
    forward=[(direction,1) for direction in range(4)
             for unused in range(offset[direction])]
    backward=[(direction,-1) for direction in range(3,-1,-1)
              for unused in range(offset[direction])]
    return forward+[(mu,1)]*3+backward

def path_quaternion(links,word):
    position=[0]*4
    answer=ONE
    for mu,direction in word:
        if direction<0:
            position[mu]-=1
        q=links[(tuple(x%3 for x in position),mu)]
        if direction<0:
            q=conjugate(q)
        answer=multiply(answer,q)
        if direction>0:
            position[mu]+=1
    return answer,tuple(position)

def path_matrix(links,word):
    # Separate matrix multiplication and independent endpoint bookkeeping.
    position=(0,0,0,0)
    answer=as_matrix(ONE)
    for mu,direction in word:
        if direction>0:
            factor=as_matrix(links[(tuple(x%3 for x in position),mu)])
            next_position=tuple(x+(1 if i==mu else 0) for i,x in enumerate(position))
        else:
            next_position=tuple(x-(1 if i==mu else 0) for i,x in enumerate(position))
            factor=dagger(as_matrix(links[(tuple(x%3 for x in next_position),mu)]))
        answer=matrix_multiply(answer,factor)
        position=next_position
    return answer,position

def rational_text(value):
    return str(value.numerator) if value.denominator==1 else str(value)

def certificate():
    configurations=[]
    total_paths=0
    total_matrix_entries=0
    noncommuting_pairs=0
    for seed in range(4):
        links=field(seed)
        assert len(links)==324
        means=[]
        for mu in range(4):
            accumulated=ZERO
            accumulated_matrix=as_matrix(ZERO)
            for offset in product(range(3),repeat=4):
                word=path_word(offset,mu)
                assert len(word)==3+2*sum(offset)
                direct,end=path_quaternion(links,word)
                independent,other_end=path_matrix(links,word)
                assert end==other_end==tuple(3 if direction==mu else 0
                                            for direction in range(4))
                assert as_matrix(direct)==independent
                assert sum(x*x for x in direct)==1
                accumulated=add(accumulated,direct)
                accumulated_matrix=matrix_add(accumulated_matrix,independent)
                total_paths+=1
                total_matrix_entries+=4
            mean=scale(accumulated,F(1,81))
            assert as_matrix(mean)==matrix_scale(accumulated_matrix,F(1,81))
            assert sum(x*x for x in mean)<=1
            means.append(mean)
        noncommuting=0
        for position in product(range(3),repeat=4):
            for mu in range(4):
                for nu in range(mu+1,4):
                    left,right=links[(position,mu)],links[(position,nu)]
                    noncommuting += multiply(left,right)!=multiply(right,left)
        assert noncommuting>0
        noncommuting_pairs+=noncommuting

        # All four outgoing links vary; this is an actually curved compact field.
        terminal=[]
        radii=[]
        for mu,axis in enumerate([1,2,3,1]):
            parameter=F(mu+1,16384)
            q=[(1-parameter**2)/(1+parameter**2),F(0),F(0),F(0)]
            q[axis]=2*parameter/(1+parameter**2)
            terminal.append(tuple(q))
            # Pauli angle 4 arctan(parameter) is bounded by 4 parameter.
            radii.append(4*parameter)
            assert sum(x*x for x in q)==1
            assert 2*(1-q[0])<= (radii[-1]/2)**2
        coupling=F(1,2)
        assert sum(radii)<=coupling**2/32
        exponent=F(0)
        for q,mean in zip(terminal,means):
            exponent += 4/coupling**2*(multiply(conjugate(q),mean)[0]-mean[0])
        assert abs(exponent)<=F(4,63)
        plaquette_energies=[]
        for mu in range(4):
            for nu in range(mu+1,4):
                q=multiply(multiply(multiply(terminal[mu],terminal[nu]),
                                     conjugate(terminal[mu])),conjugate(terminal[nu]))
                plaquette_energies.append(4*(1-q[0]))
        assert sum(energy>0 for energy in plaquette_energies)==5
        configurations.append({
            "seed":seed,
            "full_fine_sites":81,
            "full_fine_links":324,
            "actual_paths":324,
            "noncommuting_link_pairs":noncommuting,
            "means":[[rational_text(x) for x in q] for q in means],
            "terminal_total_radius":rational_text(sum(radii)),
            "terminal_log_kernel_ratio":rational_text(exponent),
            "curved_terminal_nonzero_plaquettes":5,
            "terminal_plaquette_energies":[rational_text(x) for x in plaquette_energies],
        })

    # The geometric-series upper bounds used in the analytic proof are rational.
    assert 1/(1-F(1,64))==F(64,63)
    assert F(1,2)*F(64,63)*F(1,32)==F(1,63)
    assert 1/(1-F(4,63))==F(63,59)
    assert F(63,59)-1==F(4,59)
    assert 1-3*F(4,59)==F(47,59)
    assert 3*F(63,59)*F(59,47)==F(189,47)
    assert 2*F(63,59)*F(59,47)==F(126,47)
    assert F(47,118)/F(63,59)==F(47,126)
    assert F(126,47)*F(47,252)==F(1,2)
    assert F(12,59)/(1-F(12,59))==F(12,47)
    return {
        "scope":"Exact full 81-path SU(2) kernel geometry and rational constants only.",
        "excluded_claims":[
            "No finite calculation certifies analytic, volume or depth uniformity.",
            "No Pfaffian sign theorem or physical critical root is inferred here.",
            "No field, mode, path or winding is removed from the declared kernel.",
        ],
        "path_products_checked":total_paths,
        "independent_complex_matrix_entries_checked":total_matrix_entries,
        "noncommuting_link_pairs":noncommuting_pairs,
        "maximum_original_path_length":19,
        "rational_constants":{
            "exponent_bound":"4/63",
            "ratio_majorant":"63/59",
            "partition_deviation":"12/59",
            "real_partition_fraction":"47/59",
            "same_field_partition_lower_prefactor":"47/126",
            "absolute_to_signed_ratio":"189/47",
            "source_majorant_prefactor":"126/47",
            "logarithm_majorant":"12/47",
            "interaction_relative_test":"1/2",
        },
        "configurations":configurations,
    }

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("--write",action="store_true")
    args=parser.parse_args()
    result=certificate()
    serialized=json.dumps(result,sort_keys=True,indent=2)+"\n"
    target=Path(__file__).with_name("curved_terminal_certificate.json")
    if args.write:
        target.write_text(serialized)
    else:
        assert target.read_text()==serialized,"Stored certificate differs"
    print(json.dumps({
        "status":"PASS",
        "path_products_checked":result["path_products_checked"],
        "independent_complex_matrix_entries_checked":result["independent_complex_matrix_entries_checked"],
        "noncommuting_link_pairs":result["noncommuting_link_pairs"],
        "certificate_sha256":hashlib.sha256(serialized.encode()).hexdigest(),
        "scope":result["scope"],
    },sort_keys=True))

if __name__=="__main__":
    main()
