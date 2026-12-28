#!/usr/bin/env python3
"""Independent H1/U1 progress accounting. It does not verify mathematical proofs."""
import argparse, copy, hashlib, json, subprocess
from fractions import Fraction as F
from pathlib import Path
HERE=Path(__file__).resolve().parent; ROOT=HERE.parents[2]
# Frozen rubric 1.0, never used by the official Xu scorer.
RUBRIC_SHA='4ade813c71741b1b9da75b9c604c35dec9b488deb26eb3f3d2acde5b0d832c8e'
GRADES={'0','1/4','1/2','3/4','1'}
INITIAL_SHA='44483a24f8508f3a12438f7ca5a9230ba1a1dc5fdb754528a849afd03504bd0c'

def require(cond,msg):
    if not cond: raise ValueError(msg)

def read(name):return json.loads((HERE/name).read_text())
def sha(data):return hashlib.sha256(data).hexdigest()
def blob(data):return hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()

def evidence(items):
    require(isinstance(items,list) and items,'missing evidence')
    for e in items:
        require(set(e)=={'path','commit','blob_sha'},'invalid evidence record')
        p=ROOT/e['path']; require(p.resolve().is_relative_to(ROOT.resolve()),'evidence path outside repository')
        require(len(e['commit'])==40 and len(e['blob_sha'])==40 and all(c in '0123456789abcdef' for c in e['commit']+e['blob_sha']),'invalid source pin')
        try:data=subprocess.check_output(['git','-C',str(ROOT),'show',e['commit']+':'+e['path']],stderr=subprocess.DEVNULL)
        except subprocess.CalledProcessError as ex:raise ValueError('historical evidence missing: '+e['path']) from ex
        require(blob(data)==e['blob_sha'],'evidence blob mismatch: '+e['path'])

def validate_row(s):
    require(set(s)=={'grade','basis','remaining','evidence'},'invalid atom assessment')
    require(s['grade'] in GRADES,'invalid fractional grade'); require(bool(s['basis'].strip()),'missing scope basis')
    require(bool(s['remaining'].strip())==(s['grade']!='1'),'complete row must have no residual; partial row must name residual')
    evidence(s['evidence'])

def assess(r,initial,revisions,official,check_evidence=True):
    require(set(r['systems'])=={'H1','U1'} and set(initial['systems'])=={'H1','U1'},'wrong system roster')
    require(initial['review_status']=='reviewed-initial' and bool(initial['reviewer']),'initial calibration awaits review')
    criteria={}; states={}
    for sys,rows in r['systems'].items():
        require(sum(x['weight'] for x in rows)==100 and all(type(x['weight']) is int and x['weight']>0 for x in rows),'invalid point budget')
        require(len({x['id'] for x in rows})==len(rows) and set(initial['systems'][sys])=={x['id'] for x in rows},'changed atomic roster')
        for x in rows:
            key=sys+'.'+x['id']; criteria[key]=x;states[key]=copy.deepcopy(initial['systems'][sys][x['id']]);
            if check_evidence:validate_row(states[key])
            else: require(states[key]['grade'] in GRADES,'invalid grade')
    for key,x in criteria.items():require(len(set(x['dependencies']))==len(x['dependencies']) and all(d in criteria and d!=key for d in x['dependencies']),'invalid dependency: '+key)
    visiting=set();seen=set()
    def walk(k):
        require(k not in visiting,'dependency cycle: '+k)
        if k in seen:return
        visiting.add(k)
        for d in criteria[k]['dependencies']:walk(d)
        visiting.remove(k);seen.add(k)
    for k in criteria:walk(k)
    used=set()
    for d in revisions:
        require(set(d)=={'atom','previous','new','review'},'invalid transition schema');key=d['atom'];require(key in states,'unknown transition atom')
        require(d['previous']==states[key]['grade'] and d['new']['grade']!=d['previous'],'stale or unchanged transition')
        rr=d['review'];require(set(rr)=={'id','date','author','reviewer','scope','receipt'} and all(str(x).strip() for x in rr.values()),'incomplete review receipt')
        require(rr['author']!=rr['reviewer'] and rr['id'] not in used,'not distinct review or reused receipt');used.add(rr['id'])
        if check_evidence:
            evidence([rr['receipt']]);validate_row(d['new'])
        else:require(d['new']['grade'] in GRADES,'invalid transition grade')
        states[key]=copy.deepcopy(d['new'])
    if states['H1.E4']['grade']=='1':
        require(all(states[x]['grade']=='1' for x in criteria['H1.E4']['dependencies']),'H1 final gate cannot prepay unmet atoms')
        require(isinstance(official.get('evidence',{}).get('H1'),list) and len(official['evidence']['H1'])==2,'official H1 evidence still open')
    if states['U1.U19']['grade']=='1':
        require(all(states[x]['grade']=='1' for x in criteria['U1.U19']['dependencies']) and states['H1.E4']['grade']=='1','U1 final gate cannot prepay unmet atoms')
        require(isinstance(official.get('completion'),dict) and official['completion'].get('target')=='XuGap.ActualLatticeMassGapStatement' and 'H1' in official.get('evidence',{}),'official unconditional typed completion still open')
    result={'rubric_version':r['version'],'source_main':initial['source_main'],'diagnostic_only':True,'systems':{}}
    for sys,rows in r['systems'].items():
        score=sum((x['weight']*F(states[sys+'.'+x['id']]['grade']) for x in rows),F(0))
        comp=sum(x['weight'] for x in rows if states[sys+'.'+x['id']]['grade']=='1')
        final=sys+('.E4' if sys=='H1' else '.U19')
        result['systems'][sys]={'graded':float(score),'graded_exact':str(score),'closed_atomic_weight':comp,'atoms':len(rows),'complete_atoms':sum(states[sys+'.'+x['id']]['grade']=='1' for x in rows),'terminal_complete':states[final]['grade']=='1','rows':{x['id']:{**x,**states[sys+'.'+x['id']], 'open_dependencies':[dep for dep in x['dependencies'] if states[dep]['grade']!='1']} for x in rows}}
    return result

def render(r,initial,result):
    out=['# Independent H1 and U1 progress scores','','**Diagnostic only.** The official Xu-gap rubric 2.0 (92/100 at initialization) is separate; these two scores are not added, averaged, or substituted for its last eight points. They are weighted proof obligations, not probability of success or estimated percentage of work remaining.','','| Line | Graded progress | Closed atomic weight | Atoms closed | Terminal proof |','|---|---:|---:|---:|---|']
    for sys,v in result['systems'].items():out.append(f"| {sys} | **{v['graded']:.2f}/100** | {v['closed_atomic_weight']}/100 | {v['complete_atoms']}/{v['atoms']} | {'Complete' if v['terminal_complete'] else 'Open'} |")
    out+=['','H1: a conditional continuum composition, whose declared hypotheses are not themselves lattice-existence proofs. U1: actual lattice construction through the physical unconditional mass gap, with formal and independent review requirements. A closed H1 connector can still be blocked by its upstream physical or analytic supplier; open dependency columns make that distinction explicit.','',f"Initial reviewed source main: `{initial['source_main']}`. Initial calibration reviewer: {initial['reviewer']}.",'','## Grade semantics','']
    for g,t in r['grades'].items():out.append(f'- `{g}`: {t}')
    for sys,v in result['systems'].items():
        out+=['',f'## {sys} atomic obligations','', '| Atom | Weight | Grade | Earned | Closing condition | Exact next residual |','|---|---:|---:|---:|---|---|']
        def esc(s):return s.replace('|','\\|').replace('\n',' ')
        for atom,x in v['rows'].items():out.append(f"| {atom} | {x['weight']} | {x['grade']} | {float(x['weight']*F(x['grade'])):.2f} | {esc(x['criterion'])} | {esc(x['remaining']) or 'Closed connector'} |")
        out+=['','### Evidence and bindings','']
        for atom,x in v['rows'].items():
            refs='; '.join(f"[{Path(e['path']).name}](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/{e['commit']}/{e['path']})" for e in x['evidence'])
            out.append(f"- **{atom}**: {x['basis']} Evidence: {refs}. Open upstream dependencies: {', '.join(x['open_dependencies']) or 'none'}. ")
    out+=['','## Update rule','','Do not change weights or acceptance conditions to increase a score. Add an independently reviewed evidence transition in `revisions.json` with atom, previous/new grade, exact evidence, residual and a distinct review receipt; render and check. A lower grade is allowed when a prior claim is corrected, with a new independent receipt. The final gates remain locked to the original official H1/U1 acceptance.','']
    return '\n'.join(out)

def main():
    p=argparse.ArgumentParser();p.add_argument('--check',action='store_true');a=p.parse_args()
    data=(HERE/'rubric.json').read_bytes();require(sha(data)==RUBRIC_SHA,'frozen rubric changed')
    r=json.loads(data); initial_data=(HERE/'initial.json').read_bytes();require(sha(initial_data)==INITIAL_SHA,'frozen initial calibration changed; append a reviewed transition instead'); i=json.loads(initial_data);rev=read('revisions.json');official=json.loads((ROOT/'n1/research/mass_gap_formal_20261227/evidence.json').read_text())
    result=assess(r,i,rev,official);files={'assessment.json':json.dumps(result,indent=2,ensure_ascii=False)+'\n','SCORE.md':render(r,i,result)}
    for name,content in files.items():
        dest=HERE/name
        if a.check:require(dest.is_file() and dest.read_text()==content,'stale '+name)
        else:dest.write_text(content)
    print(json.dumps({k:{t:v[t] for t in ['graded','closed_atomic_weight','terminal_complete']} for k,v in result['systems'].items()},ensure_ascii=False))
if __name__=='__main__':main()
