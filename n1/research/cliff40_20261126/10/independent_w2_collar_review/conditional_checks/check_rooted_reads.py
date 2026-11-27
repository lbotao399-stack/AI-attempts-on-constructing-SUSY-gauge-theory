import json,sys
from collections import Counter

def analyze(words, contacts, physical_complete=False):
    def edges(word):
        out=[]
        for a,b in zip(word,word[1:]):
            a,b=tuple(a),tuple(b)
            if len(a)!=len(b) or sum(abs(x-y) for x,y in zip(a,b))!=1:
                raise ValueError("fixture requires unit nearest-neighbor links")
            out.append(tuple(sorted((a,b))))
        return Counter(out)
    loops={k:edges(v) for k,v in words.items()}
    if not loops or any(len(v)<2 or v[0]!=v[-1] for v in words.values()):
        raise ValueError("nonempty closed loop(s) required")
    marks={k:set(edges(v)) for k,v in contacts.items()}
    report={}
    for name,c in loops.items():
        private={e for e,n in c.items() if n==1 and all(e not in d for k,d in loops.items() if k!=name)}
        hits={k:len(set(c)&d) for k,d in marks.items()}
        report[name]={'occurrences':sum(c.values()),'entity_links':len(c),
            'private_once':len(private),'contact_overlaps':hits,
            'private_contact_free':len(private-set().union(*marks.values()))}
    return {'entity_links':len(set().union(*loops.values())),
            'loops':report,
            'loop_kernel_applicable_after_shared_noise_conditioning':all(x['private_once']>0 for x in report.values()),
            'physical_C16_mark_bound':'NOT_ESTABLISHED',
            'reason':'literal support incomplete' if not physical_complete else 'geometry does not imply joint cumulant bound'}

def square(x,y,L=3):
    return [(x+i,y) for i in range(L)]+[(x+L,y+i) for i in range(L)]+[(x+L-i,y+L) for i in range(L)]+[(x,y+L-i) for i in range(L)]+[(x,y)]

if len(sys.argv)>1:
    s=json.load(open(sys.argv[1]))
    print(json.dumps(analyze(s['words'],s.get('contacts',{}),s.get('physical_complete',False)),indent=2))
else:
    cases={
      'adjacent':analyze({'root':square(0,0),'right':square(3,0)}, {'contact':[(1,0),(2,0)]}),
      'duplicate':analyze({'root':square(0,0),'copy':list(reversed(square(0,0)))},{}),
      'vertex_only':analyze({'root':square(0,0),'diag':square(3,3)}, {}),
    }
    a=cases['adjacent']; assert a['entity_links']==21
    assert a['loops']['root']['private_once']==9 and a['loops']['root']['private_contact_free']==8
    assert a['loops']['right']['contact_overlaps']=={'contact':0}
    assert not cases['duplicate']['loop_kernel_applicable_after_shared_noise_conditioning']
    assert cases['vertex_only']['loops']['diag']['private_once']==12
    print(json.dumps(cases,indent=2))
