"""Text search: how precisely do the pinned notes of the common residual trajectory cite November?"""
import subprocess,re
def git(*a): return subprocess.run(['git','-c','gc.auto=0',*a],capture_output=True,text=True,errors='replace').stdout
REV='a002e87657453c850337ec0c5d6a2112a4485110'
P=REV+':n1/research/mass_gap_d01_common_residual_trajectory_20261229/sources.txt'
rows=[l.split() for l in git('show',P).splitlines() if l.strip()]
md=[(b,p) for b,p in rows if p.endswith('.md') and p!='n1/milestones/catalog.md']
cite=re.compile(r'OpenAI-informal-20261115|693327be07b6|November(?! 2026)')
loc=re.compile(r'§+\s*\d|\(\d+\.\d+[a-z]?\)|(?:Theorem|Lemma|Proposition|Corollary) \d')
num=re.compile(r'\((?:[1-9]|1\d|4[0-9]|11[6-9]|12\d)\.\d+\)')
cls={'exact':[], 'sections':[], 'generic':[], 'none':[]}
for b,p in md:
    t=git('cat-file','-p',b); s=[re.sub(r'\s+',' ',x) for x in re.split(r'(?<=[.;:])\s+(?=[A-Z\[*`(])|\n\n',t) if cite.search(x)]
    if not s: cls['none'].append(p); continue
    j=' '.join(re.sub(r'\]\([^)]*\)',']',x) for x in s)
    if re.search(r'\(\d+\.\d+\)|(?:Theorem|Lemma|Proposition) \d',j): cls['exact'].append(p)
    elif re.search(r'§',j): cls['sections'].append(p)
    else: cls['generic'].append(p)
print('rows',len(rows),'notes',len(md)); [print(k,len(v)) for k,v in cls.items()]
for k in ('exact','sections'): print(k,[x.split('/')[-1] for x in cls[k]])
print('gaussian pinned directly:',any('overlap_spin_gaussian' in p for _,p in rows),'components:',any('occupied_components' in p for _,p in rows))
