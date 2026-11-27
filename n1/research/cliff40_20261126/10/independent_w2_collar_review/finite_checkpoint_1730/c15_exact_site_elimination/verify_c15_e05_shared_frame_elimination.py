from itertools import product
from math import prod

# Actual 16 sites and 64 positive labels, with synthetic tiny edge factor payload.
N=16; FULL=tuple((v,axis) for v in range(N) for axis in range(4))
def end(e):v,a=e;return v^(1<<(3-a))
FOREST=tuple((v,next(a for a in range(4) if v & (1<<(3-a)))) for v in range(1,N))
FACE=tuple((v,a) for v,a in FULL if (v & 1)==0 and a<3)
CYCLE=tuple((v,a) for v,a in FULL if v in (0,4,8,12) and a<2)
def canonical(u,v): return tuple(sorted((u,v)))
def graph(edges):
    adj={x:set() for x in range(N)}
    for e in edges:
        u,v=e[0],end(e);adj[u].add(v);adj[v].add(u)
    return adj
def order(edges):
    adj=graph(edges); todo=[]
    while adj:
        def key(v):
            n=sorted(adj[v])
            miss=sum(1 for i,w in enumerate(n) for x in n[i+1:] if x not in adj[w])
            return miss,len(n),v
        v=min(adj,key=key); ss=sorted(adj[v]); todo.append((v,len(ss)))
        for u in ss:
            adj[u].remove(v);adj[u].update(set(ss)-{u})
        del adj[v]
    return todo
def mul(a,b):return a[0]*b[0],a[1]*b[0]+a[0]*b[1]
def fac(e,a,b):
    v,ax=e
    return 2+((v+2*ax+3*a+b)%5), ((v+ax+a-2*b)%7)-3
def eliminate(edges,k,ev=None):
    # Unit site prior, divide by k**16 after all sites sum for synthetic uniform priors.
    def fmake(e):
        u,v=e[0],end(e);scope=canonical(u,v)
        return scope,{row:fac(e,*row if u<v else row[::-1]) for row in product(range(k),repeat=2)}
    fs=[fmake(e) for e in edges]+[((v,),{(x,):(1,0) for x in range(k)}) for v in range(N)]
    events=order(edges); rows=0; peak=1
    for v,w in events:
        cur=[f for f in fs if v in f[0]]
        fs=[f for f in fs if v not in f[0]]
        scope=tuple(sorted(set().union(*(f[0] for f in cur))))
        where={u:i for i,u in enumerate(scope)};ix=where[v]
        outscope=tuple(u for u in scope if u!=v)
        assert len(outscope)==w
        select=[tuple(where[u] for u in sc) for sc,_ in cur]
        out={}
        for row in product(range(k),repeat=len(scope)):
            if ev is not None and v in ev and row[ix]!=ev[v]:continue
            z=(1,0)
            for sel,(_,f) in zip(select,cur):z=mul(z,f[tuple(row[i] for i in sel)])
            rid=row[:ix]+row[ix+1:];old=out.get(rid,(0,0))
            out[rid]=(z[0]+old[0],z[1]+old[1])
            rows+=1
        peak=max(peak,k**len(scope));fs.append((outscope,out))
    out=(1,0)
    for sc,f in fs:
        assert not sc
        out=mul(out,f.get((),(0,0)))
    return out,(max(w for _,w in events),peak,rows)
def brute(edges,k,ev=None):
    active=sorted(set(v for e in edges for v in (e[0],end(e))) | set(ev or ()))
    out=(0,0)
    for row in product(range(k),repeat=len(active)):
        lab=dict(zip(active,row))
        if any(lab[v]!=s for v,s in (ev or {}).items()):continue
        z=(1,0)
        for e in edges:z=mul(z,fac(e,lab[e[0]],lab[end(e)]))
        out=(out[0]+z[0],out[1]+z[1])
    scale=k**(N-len(active))
    return out[0]*scale,out[1]*scale

def main():
    assert len(FULL)==64 and len({canonical(e[0],end(e)) for e in FULL})==32
    assert len(FOREST)==15 and len(FACE)==24 and len(CYCLE)==8
    for title,edges,k in (("spanning tree",FOREST,3),("square parallel cycle",CYCLE,3),
                           ("3D face",FACE,3),("whole 64",FULL,2),("whole 64",FULL,3)):
        f,t=eliminate(edges,k); print(f"{title}: edge={len(edges)}, k={k}, width={t[0]}, peak={t[1]}, rows={t[2]}")
        if title in ("square parallel cycle","3D face"):
            assert f==brute(edges,k)
        if title=="whole 64" and k==2:
            assert f==brute(edges,k)
        a,_=eliminate(edges,k,{0:0}); b,_=eliminate(edges,k,{0:1})
        cc,_=eliminate(edges,k,{0:2}) if k==3 else ((0,0),None)
        assert tuple(x+y+z for x,y,z in zip(a,b,cc))==f
    assert max(w for _,w in order(FOREST))==1
if __name__=="__main__":main()
