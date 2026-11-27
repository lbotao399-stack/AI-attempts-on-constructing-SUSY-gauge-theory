"""Actual native all-tag factor on the exact U=I fiber, fixed V."""
import json, sys
from fractions import Fraction as F
from fixed_link_jet import SOURCE_SHA, pin_sources, jet, rational
import mpmath as m

SOURCE_SHA.update({'Patch.lean':'1ba0ee683120d9355e9501b8139a31e8b8b752b8',
                   'OctoberMarkedNoiseLaw.lean':'1db2554b95252eea69f0dacae7ba4b4a234d1fda'})

FIELDS={'axis','beta_rep','kernel_penalty','coarse_side','L','J','bond_site','bond_direction','terminal_link'}
I=[1,0,0,0]

def positive_int(x,min_value):
    if type(x) is not int or x<min_value: raise ValueError('invalid lattice parameter')
    return x

def run(d):
    pin_sources()
    if set(d)!=FIELDS or d['axis']!='incoming_Rep.beta':
        raise ValueError('must declare incoming_Rep.beta; no bare beta substitution')
    n=positive_int(d['coarse_side'],1)
    L=positive_int(d['L'],3)
    positive_int(d['J'],4)
    if L%2==0: raise ValueError('L must be odd')
    site=d['bond_site']
    if not isinstance(site,list) or len(site)!=4 or any(type(x) is not int or x<0 or x>=n for x in site):
        raise ValueError('not a coarse site')
    if positive_int(d['bond_direction'],0)>3: raise ValueError('bad edge axis')
    count=4*n**4
    # Frame and predictor choices on U=I are probability-normalized in
    # Block.chosen. They all map to I on this exact fiber, so the signed-free
    # kernel factor and all its beta jets are constant in tags.
    with m.workdps(55):
        k,dk,d2k=jet(d['beta_rep'],d['kernel_penalty'],d['terminal_link'],I,digits=55)
        g,dg,_=jet(d['beta_rep'],d['kernel_penalty'],I,I,digits=55)
        rest=g**(count-1)
        payload={'all_tag_density':k*rest, 'marked_link_10':dk*rest,
                 'marked_link_20':d2k*rest,
                 'global_Rep_beta_10':dk*rest+k*(count-1)*dg*g**(count-2)}
    return {'status':'SOURCE_FIBER_ONLY_NOT_CALENDAR_ADMITTED','edge_count':count,
            'tag_mass':'1',**{a:(str(v) if isinstance(v,F) else m.nstr(v,54)) for a,v in payload.items()}}

if __name__=='__main__': print(json.dumps(run(json.load(sys.stdin)),indent=2))
