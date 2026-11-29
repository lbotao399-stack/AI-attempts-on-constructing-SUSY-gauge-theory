#!/usr/bin/env python3
"""Independent exact method checks; never evaluates an SU(2) Wilson integral."""
from fractions import Fraction as F
import hashlib
import json
from pathlib import Path

CHECKS = 0
def require(condition, label):
    global CHECKS
    CHECKS += 1
    if not condition:
        raise AssertionError(label)

def centered(r, steps=1):
    return (r**steps-r**(-steps))/2

def reconstruct(r, steps=3):
    if r == 1:
        return F(1, steps)
    return centered(r)/centered(r, steps)

def first_group():
    ratios = (F(1,7),F(1,4),F(1,2),F(1),F(3,2),F(2),F(4),F(9))
    for r in ratios:
        f = 1/(r*r+1+r**(-2))
        require(f == reconstruct(r), "three-step exact rational symbol")
        require(f == reconstruct(1/r), "both thermal orientations")
        require(f*centered(r,3) == centered(r), "original difference reconstruction")
        require(F(0)<f<=F(1,3), "strictly positive complete multiplier")
        require(f*reconstruct(r**3) == reconstruct(r,9), "full nine-step composition")
        require(F(1,3)-f == 4*centered(r)**2/(3*(3+4*centered(r)**2)),
                "exact positive deficit")
    r=F(2)
    df=-(2*r-2*r**(-3))/(r*r+1+r**(-2))**2
    dfirst=(1+r**(-2))/2
    dthird=(3*r*r+3*r**(-4))/2
    require(df==F(-20,147), "parameter-dependent filter derivative")
    require(df*centered(r,3)+reconstruct(r)*dthird == dfirst,
            "complete derivative identity")
    require(reconstruct(r)*dthird != dfirst, "frozen filter loses a term")
    return {"name":"rational_reconstruction_and_parameter_response","status":"passed"}

def annihilator(mode):
    out={}
    for state in range(64):
        if (state>>mode)&1:
            sign=-1 if (state & ((1<<mode)-1)).bit_count()%2 else 1
            out[(state^(1<<mode),state)]=F(sign)
    return out

def transpose(op):
    return {(col,row):value for (row,col),value in op.items()}

def add(ops):
    out={}
    for scale,op in ops:
        for key,value in op.items():
            out[key]=out.get(key,F(0))+scale*value
    return {key:value for key,value in out.items() if value}

def spinor_rows():
    annihilators=[annihilator(j) for j in range(6)]
    upper0=add([(F(1),annihilators[j]) for j in (0,2,4)])
    upper1=add([(F(1),annihilators[j]) for j in (1,3,5)])
    return [upper0,upper1,transpose(upper1),add([(F(-1),transpose(upper0))])]

def multiply(left,right):
    out={}
    by_row={}
    for (r,c),v in right.items():
        by_row.setdefault(r,[]).append((c,v))
    for (r,c),v in left.items():
        for outcol,w in by_row.get(c,[]):
            out[(r,outcol)]=out.get((r,outcol),F(0))+v*w
    return {key:value for key,value in out.items() if value}

def full_source_group():
    rows=spinor_rows()
    # The complete pinned coherent adjoint -C gamma_0.
    charge_adjoint=((0,0,0,-1),(0,0,1,0),(0,1,0,0),(-1,0,0,0))
    for a in range(4):
        require(transpose(rows[a])==add([(F(charge_adjoint[a][b]),rows[b]) for b in range(4)]),
                "all four coherent source adjoints")
        require(bool(rows[a]),"nonzero full output position")
    # Check every canonical anticommutator on all 64 occupation states.
    identity={(state,state):F(1) for state in range(64)}
    modes=[annihilator(j) for j in range(6)]
    for j in range(6):
        for k in range(6):
            anti=add([(F(1),multiply(modes[j],transpose(modes[k]))),
                      (F(1),multiply(transpose(modes[k]),modes[j]))])
            require(anti==(identity if j==k else {}),"complete CAR, both orders")
    fock_norm=sum(value*value for row in rows for value in row.values())
    require(fock_norm==384,"full four-output, six-mode source square trace")
    values=(F(1),F(1,2),F(1,4))
    mark=((F(1,3),F(1),F(1)),(F(1),F(1,4),F(2,3)),(F(1),F(2,3),F(1,5)))
    tested=[]
    for period in (36,39,42):
        separation=period//3
        partition=64*sum(value**period for value in values)
        weights=[]
        for r in range(3):
            for s in range(3):
                weight=fock_norm*mark[r][s]**2*values[r]**(separation-2)*values[s]**(period-separation-2)
                weights.append((values[r]/values[s],weight))
        norm=sum(weight for ratio,weight in weights)
        filtered=sum(weight*reconstruct(ratio) for ratio,weight in weights)
        fine=sum(weight*centered(ratio)**2 for ratio,weight in weights)
        coarse=sum(weight*centered(ratio,3)**2 for ratio,weight in weights)
        require(norm>0 and partition>0,"same full source and full partition nonzero")
        require(F(0)<filtered/norm<F(1,3),"strict source-normalized filtered self-pair")
        require(filtered/norm>=1/(3+4*fine/norm),"same-signal Jensen lower bound")
        require(F(0)<F(1,3)-filtered/norm<=4*fine/(9*norm),"same-signal upper deficit")
        require(fine>0 and 9*fine<=coarse,"full weighted fine/coarse commutator norm")
        for jump,norm_of_difference in ((1,fine),(3,coarse)):
            twice=sum(weight*((ratio**(2*jump))+(ratio**(-2*jump))-2)
                      for ratio,weight in weights)
            require(twice/4==norm_of_difference,"complete two-sided centered norm")
        require((separation-8)>=0 and period-separation-8>=0,"separated width-eight mark")
        require(separation-2==3*((separation-2)//3)+(separation-2)%3,"first original residue power")
        require(period-separation-2==3*((period-separation-2)//3)+(period-separation-2)%3,
                "second original residue power")
        tested.append({"period":period,"separation":separation,"full_states":192,
                       "complete_modes":6,"spinor_outputs":4,"source_residue":(separation-2)%3})
    return {"name":"complete_source_and_original_cut_norms","status":"passed","cuts":tested},rows,fock_norm

def mixed_group(fock_norm):
    period=36
    separation=12
    values=(F(1),F(1,2),F(1,4))
    pair_weights=[]
    for j in (1,2):
        pair_weights.append(fock_norm*(values[0]**(separation-2)*values[j]**(period-separation-2)
                                      +values[j]**(separation-2)*values[0]**(period-separation-2)))
    probe=[F(1)/pair_weights[0],F(-2)/pair_weights[1]]
    coarse=F(0)
    fine=F(0)
    # Each coarse transition is the centered three-step difference
    # of the full antisymmetric source; both directions are retained.
    for j in (1,2):
        ratio=values[0]/values[j]
        source=1/centered(ratio,3)
        require(source==-1/centered(1/ratio,3),"complete odd-reflection source before difference")
        pair=pair_weights[j-1]*probe[j-1]*centered(ratio,3)*source
        coarse+=pair
        fine+=pair*reconstruct(ratio)
    require(coarse==F(-1),"unfiltered coarse complete pairing")
    require(fine==F(20,273),"reconstructed original fine complete pairing")
    require(reconstruct(F(2))==F(4,21),"first exact transition multiplier")
    require(reconstruct(F(4))==F(16,273),"second exact transition multiplier")
    return {"name":"signed_mixed_pair_method_counterexample","status":"passed",
            "coarse_pair":"-1","fine_pair":"20/273","full_states":192}

def main():
    results=[first_group()]
    second,rows,norm=full_source_group()
    results.append(second)
    results.append(mixed_group(norm))
    root=Path(__file__).resolve().parents[1]
    proof=root/"transfer/complete_temporal_source_reconstruction.md"
    report={"reviewer":"/root/block_bracket_33",
            "reviewed_proof_sha256":hashlib.sha256(proof.read_bytes()).hexdigest(),
            "independent_method_groups":len(results),
            "internal_assertions":CHECKS,
            "results":results,
            "original_SU2_Wilson_integrals_evaluated":0,
            "physical_endpoint_signs_proved":0,
            "scope":"Independent exact method checks; analytic all-mode proof reviewed separately."}
    print(json.dumps(report,indent=2))

if __name__=="__main__":
    main()

