"""C16 derivative-axis gate; does not promote synthetic input to physical data."""
from dataclasses import dataclass,asdict
from enum import Enum
import json

class Axis(str,Enum):
    COARSE_LEFT_PATH='COARSE_LEFT_PATH'
    INCOMING_REP_BETA='INCOMING_REP_BETA'
    ORIGINAL_WARD_SCHUR_SOURCE='ORIGINAL_WARD_SCHUR_SOURCE'

@dataclass(frozen=True)
class Binding:
    derivative_axis:str
    held_fixed:tuple
    generator_id:str
    raw_weight_model:str
    contact_convention:str

COARSE=Binding(Axis.COARSE_LEFT_PATH.value,
    ('fine_U','tag','Q','incoming_Rep_beta','kernel_penalty','original_source','signed_fine_weight'),
    'manifest:left_exp(epsilon*k_e*T)',
    'only_original_tagged_gauge_kernel_varies',
    'B_plus_A_squared; common_link_normalizer_constant')

def verify(candidate,*,expected,requested_axis):
    if requested_axis!=expected.derivative_axis:
        raise ValueError('REQUESTED_AXIS_NOT_IN_TRUSTED_BINDING')
    if candidate!=json.loads(json.dumps(asdict(expected))):
        raise ValueError('DERIVATIVE_AXIS_OR_FIXED_SCOPE_MISMATCH')
    if expected != COARSE:
        raise ValueError('NO_VERIFIED_PHYSICAL_SOURCE_TAPE_ROUTE')
    return 'SYNTHETIC_COARSE_PATH_ONLY'

def self_test():
    d=json.loads(json.dumps(asdict(COARSE)))
    assert verify(d,expected=COARSE,requested_axis=Axis.COARSE_LEFT_PATH)=='SYNTHETIC_COARSE_PATH_ONLY'
    contaminated=[(d,Axis.ORIGINAL_WARD_SCHUR_SOURCE),
                  (d,Axis.INCOMING_REP_BETA),
                  ({**d,'held_fixed':['fine_U']},Axis.COARSE_LEFT_PATH),
                  ({**d,'generator_id':'right multiplication'},Axis.COARSE_LEFT_PATH),
                  ({**d,'contact_convention':'drop B'},Axis.COARSE_LEFT_PATH)]
    for candidate,request in contaminated:
        try: verify(candidate,expected=COARSE,requested_axis=request)
        except ValueError: pass
        else: raise AssertionError('unsafe binding passed')
    from c16_axis_counterexample import check
    out=check()
    assert out=={'coarse_angle_at_beta_zero':'0','incoming_Rep_beta':'57/50','independent_scalar_source':'4'}
    print('PASS positive coarse axis and five wrong-axis/scope controls; no physical promotion')

if __name__=='__main__':self_test()
