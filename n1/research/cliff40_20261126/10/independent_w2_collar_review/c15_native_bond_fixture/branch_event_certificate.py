"""Finite exact interval gate for fixed-terminal branch-event mass."""
from fractions import Fraction as F
from tagged_alignment_tie import run as native_tie

def bounds(x):
    a,b=map(F,x)
    if not a<=b: raise ValueError('inverted interval')
    return a,b

def lt_zero(x):
    a,b=bounds(x)
    return 'OPEN' if b<0 else 'FALLBACK' if a>=0 else 'UNKNOWN'

def le_zero(x):
    a,b=bounds(x)
    return 'ELIGIBLE' if b<=0 else 'INELIGIBLE' if a>0 else 'UNKNOWN'

def stable(old,new,op):
    return op(old)!='UNKNOWN' and op(old)==op(new)

def predictor_gap(norm2, threshold2):
    # usesBest iff ||mean|| > 1−cut; both nonnegative for this input gate.
    a,b=bounds(norm2);c,d=bounds(threshold2)
    if not 0<=a<=b<=1 or not 0<=c<=d<=1:
        raise ValueError('invalid unit quaternion norm/cut interval')
    return c-b,d-a # negative iff proved open

def certify(rows,law,roster):
    if not law or not rows or not roster:raise ValueError('missing independently bound finite law')
    badUpper=goodLower=posLower=negUpper=absUpper=absLower=F(0)
    seen=set()
    for row in rows:
        if row['law']!=law or row['id'] in seen:raise ValueError('mixed law or duplicate row')
        seen.add(row['id'])
        cut_keys=[(r['id'],r['type']) for r in row['cuts']]
        if row['id'] not in roster or sorted(cut_keys)!=sorted(roster[row['id']]) or len(cut_keys)!=len(set(cut_keys)):
            raise ValueError('missing native cut coverage')
        a,b=bounds(row['abs_weight'])
        if a<0:raise ValueError('negative absolute weight')
        if row['sign']=='+':posLower+=a
        elif row['sign'] in ('-','UNKNOWN'):negUpper+=b
        else:raise ValueError('invalid sign')
        absUpper+=b
        absLower+=a
        good=bool(row['cuts'])
        for pair in row['cuts']:
            op={'frame':lt_zero,'predictor':lt_zero,'eligibility':le_zero}[pair['type']]
            good=good and stable(pair['before'],pair['after'],op)
        if good:goodLower+=a
        else:badUpper+=b
    if seen!=set(roster):raise ValueError('missing law roster row')
    if absLower<=0:raise ValueError('unresolved positive absolute normalization')
    margin=posLower-negUpper
    return {'event_probability_upper':str(badUpper/(badUpper+goodLower)),
            'positive_signed_margin_lower':str(margin),'bad_over_signed_upper':str(badUpper/margin) if margin>0 else None,
            'absolute_mass_upper':str(absUpper)}

def check():
    ctrl=native_tie()
    n2=F(ctrl['cut_norm2'])
    from tagged_alignment_tie import a
    w=F(ctrl['native_prediction_A_mass'])
    norm2=lambda t:1-2*w*(1-w)*(1-a(t)[0])
    b=norm2(F(499,1000)); c=norm2(F(501,1000))
    base=(n2,n2)
    assert lt_zero(predictor_gap((b,b),base))=='OPEN'
    assert lt_zero(predictor_gap(base,base))=='FALLBACK' # equality
    assert lt_zero(predictor_gap((c,b),base))=='UNKNOWN'
    assert le_zero((0,0))=='ELIGIBLE'
    good={'id':'a','law':'synthetic-pinned','sign':'+','abs_weight':('3','4'),
      'cuts':[dict(id='native-bond',type='predictor',before=predictor_gap((b,b),base),after=predictor_gap((b,b),base))]}
    bad={'id':'b','law':'synthetic-pinned','sign':'UNKNOWN','abs_weight':('1/4','1/2'),
      'cuts':[dict(id='native-bond',type='predictor',before=predictor_gap((b,b),base),after=predictor_gap((c,b),base))]}
    roster={key:[('native-bond','predictor')] for key in ('a','b')}
    res=certify([good,bad],'synthetic-pinned',roster)
    assert res['event_probability_upper']=='1/7'
    assert res['positive_signed_margin_lower']=='5/2'
    assert res['bad_over_signed_upper']=='1/5'
    no_margin=certify([{**good,'abs_weight':('1/4','4')},bad],'synthetic-pinned',roster)
    assert no_margin['bad_over_signed_upper'] is None
    for wrong in ([good,good],[good,{**bad,'law':'alien'}],[good],[good,{**bad,'cuts':[]}]):
        try:certify(wrong,'synthetic-pinned',roster)
        except ValueError:pass
        else:raise AssertionError('identity control not rejected')
    return res
if __name__=='__main__':print(check())
