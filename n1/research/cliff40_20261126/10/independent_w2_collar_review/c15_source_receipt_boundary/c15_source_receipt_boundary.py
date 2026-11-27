"""Portable fail-closed C15 provenance preflight (not a physics certifier)."""
import hashlib,json,re
H64=re.compile(r'^[a-f0-9]{64}$')
H40=re.compile(r'^[a-f0-9]{40}$')
# Exact conservative floor from W>89/10 at J>=4, rounded to an odd integer.
_FLOOR=(89**16//10**16)+1
CALENDAR_ODD_FLOOR=_FLOOR if _FLOOR%2 else _FLOOR+1
OCT='3456e5e75cf8d4cd558955a5c7638fba2d68f464'
PIN156='99659dfc3f2bd752fd64dc763bc05c4aa2155a59'
PIN173='6f35f9b6f6f9a4b23df8cd97ceab08ab6ab3e5f8'
FIXED_PINS={
 'CURVED_156':(PIN156,'75ed57ac564ec4296b8d05c090e3c1bb965c16db','SPEC_ONLY'),
 'NATIVE_173_BODY':(PIN173,'d42c12a2a43e0742bb74f7b75b735a17bd27109f','OCTOBER_TAGGED'),
 'CANONICAL_173_SOURCE':(PIN173,'4f43d20d6cd9db127f2ba5cfa0c671c7eb46a02c','CANONICAL_81_PATH'),
 'ALGEBRA_173_TABLE':(PIN173,'998fd02a4447abc83b448adefd7bdd467e350df8','ALGEBRA_ONLY'),
 'OCTOBER_HISTORY':(OCT,'33365810cb4e12dac569e2e3b8d5436268614c0f','OCTOBER_TAGGED'),
 'OCTOBER_BLOCK':(OCT,'b5b53828c5fb3fe94e1a69a4b0a24625371290ad','OCTOBER_TAGGED')}
COMMON={'schema','law_kind','pins','step','anchors','law'}
STEP={'fine_side','coarse_side','odd_L','stage_index'}
ANCHOR={'fixed_terminal','source_pair_order_orientation','left_tangent','incoming_body','complement','producer','raw_export','denominator_margin'}
EXCLUSIVE={
 'OCTOBER_TAGGED':{'calendar_fits','branches','native_tag_prior','incoming_rep_beta','kernel_penalty'},
 'CANONICAL_81_PATH':{'forest81_definition','canonical_law_receipt','intrinsic_coarse_chart','native_canonical_beta'}}
def digest(d):
    return hashlib.sha256(json.dumps(d,sort_keys=True,separators=(',',':')).encode()).hexdigest()
def require(ok,msg):
    if not ok:raise ValueError(msg)
def preflight(d, trusted=None):
    require(type(d) is dict and set(d)==COMMON and d['schema']=='C15_PHASE_BOUNDARY_V1','STRUCTURE')
    kind=d['law_kind']
    require(type(kind) is str and kind in EXCLUSIVE and type(d['law']) is dict and set(d['law'])==EXCLUSIVE[kind],'LAW_FIELDS_MIXED_OR_MISSING')
    require(type(d['anchors']) is dict and set(d['anchors'])==ANCHOR,'SOURCE_FIELDS')
    all_anchors={**d['anchors'],**d['law']}
    require(all(type(x) is str and H64.fullmatch(x) for x in all_anchors.values()),'SOURCE_FIELDS')
    require(type(d['pins']) is list and bool(d['pins']),'SOURCE_PINS')
    seen=set()
    for p in d['pins']:
        require(type(p) is dict and set(p)=={'id','commit','blob'},'SOURCE_PINS')
        i=p['id']; require(type(i) is str and i in FIXED_PINS and i not in seen,'SOURCE_PINS')
        a,b,f=FIXED_PINS[i];seen.add(i)
        require(p['commit']==a and p['blob']==b and H40.fullmatch(a) and H40.fullmatch(b),'SOURCE_PINS')
        require(f in (kind,'SPEC_ONLY'),'CROSS_LAW_OR_ALGEBRA_PIN')
    require('CURVED_156' in seen,'MISSING_ORIGINAL_FIXED_TERMINAL_SPEC')
    req={'OCTOBER_HISTORY','OCTOBER_BLOCK'} if kind=='OCTOBER_TAGGED' else {'CANONICAL_173_SOURCE'}
    require(req<=seen,'MISSING_OWN_LAW_PINS')
    s=d['step']
    require(type(s) is dict and set(s)==STEP and all(type(x) is int for x in s.values()),'STEP_FIELDS')
    L=s['odd_L']
    require(L>=3 and L%2==1 and s['coarse_side']>0 and s['fine_side']==L*s['coarse_side'] and s['stage_index']>=0,'STEP_GEOMETRY')
    if kind=='CANONICAL_81_PATH':
        return 'CANONICAL_ONLY_NOT_NATIVE_C15'
    # Necessary, not sufficient: see Stage.slow_selector and Fits.logCost.
    require(L>=CALENDAR_ODD_FLOOR,'NATIVE_CALENDAR_LOGCOST_FLOOR')
    # Only independently verified anchors may cross the structural boundary.
    # Dictionary comes from a separate verification context; not part of d.
    if trusted is None:return 'NO_INDEPENDENT_ACTUAL_RECEIPT'
    require(trusted.get(digest(d))==all_anchors,'NO_INDEPENDENT_ACTUAL_RECEIPT')
    return 'BOUND_INPUT_ONLY_PHYSICS_NOT_CHECKED'

def pin(i):
    a,b,_=FIXED_PINS[i]
    return {'id':i,'commit':a,'blob':b}
def regression():
    # These heads are authentic; all empty evidence is represented as shape
    # placeholders only to exercise rejection, never declared trusted.
    z='0'*64
    native={'schema':'C15_PHASE_BOUNDARY_V1','law_kind':'OCTOBER_TAGGED',
            'pins':[pin(x) for x in ('CURVED_156','OCTOBER_HISTORY','OCTOBER_BLOCK','NATIVE_173_BODY')],
            'step':dict(fine_side=48,coarse_side=16,odd_L=3,stage_index=0),
            'anchors':dict.fromkeys(ANCHOR,z),'law':dict.fromkeys(EXCLUSIVE['OCTOBER_TAGGED'],z)}
    canonical={**native,'law_kind':'CANONICAL_81_PATH',
            'pins':[pin(x) for x in ('CURVED_156','CANONICAL_173_SOURCE')],
            'law':dict.fromkeys(EXCLUSIVE['CANONICAL_81_PATH'],z)}
    assert preflight(canonical)=='CANONICAL_ONLY_NOT_NATIVE_C15'
    admissible_shape={**native,'step':dict(fine_side=CALENDAR_ODD_FLOOR,coarse_side=1,odd_L=CALENDAR_ODD_FLOOR,stage_index=0)}
    assert preflight(admissible_shape)=='NO_INDEPENDENT_ACTUAL_RECEIPT'
    assert preflight(admissible_shape,{digest(admissible_shape): {**native['anchors'], **native['law']}})=='BOUND_INPUT_ONLY_PHYSICS_NOT_CHECKED'
    failures=[
      ({**native,'step':dict(fine_side=65537,coarse_side=1,odd_L=65537,stage_index=0)},'NATIVE_CALENDAR_LOGCOST_FLOOR'),
      ({**native,'law_kind':[]},'LAW_FIELDS_MIXED_OR_MISSING'),
      (native,'NATIVE_CALENDAR_LOGCOST_FLOOR'),
      ({**native,'pins':native['pins']+[pin('CANONICAL_173_SOURCE')]},'CROSS_LAW_OR_ALGEBRA_PIN'),
      ({**native,'pins':native['pins']+[pin('ALGEBRA_173_TABLE')]},'CROSS_LAW_OR_ALGEBRA_PIN'),
      ({**native,'law':{**native['law'],'forest81_definition':z}},'LAW_FIELDS_MIXED_OR_MISSING'),
      ({**native,'law':{k:v for k,v in native['law'].items() if k!='branches'}},'LAW_FIELDS_MIXED_OR_MISSING')]
    for row,reason in failures:
        try:preflight(row)
        except ValueError as err:assert str(err)==reason
        else:raise AssertionError('accepted '+reason)
    return {'canonical':'NOT_NATIVE_C15','authentic_pin_negative_controls':len(failures),'accepted_physical':0,'necessary_odd_floor':CALENDAR_ODD_FLOOR}
if __name__=='__main__':print(json.dumps(regression(),sort_keys=True))
