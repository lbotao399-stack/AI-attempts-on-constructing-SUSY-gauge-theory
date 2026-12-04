let checks=0;
const eq=(a,b)=>{if(a!==b)throw Error(a+" != "+b);checks++;};
const ok=a=>{if(!a)throw Error("false");checks++;};
const mul=(a,b)=>a.map(r=>b[0].map((_,j)=>r.reduce((s,v,k)=>s+v*b[k][j],0n)));
const col=a=>a.map(x=>[x]), tr=a=>a.reduce((s,r,i)=>s+r[i],0n), prod=x=>x.reduce(mul);
const dot=(r,b)=>mul([r],col(b))[0][0];
const states=[[2,0,0,0],[-2,0,0,0],[0,0,2,0],[1,-1,1,1]].map(q=>[1n,...q.map(BigInt)]);
const twist=[[-1,0,0,0],[0,1,0,0],[0,0,0,1],[0,0,1,0]];
const diag=(j,seam)=>[[4n*(1n+j),0n,0n,0n,0n],...Array.from({length:4},(_,a)=>[0n,...Array.from({length:4},(_,b)=>j*BigInt(seam?twist[a][b]:a===b?1:0))])];
const outer=(u,v)=>u.map(a=>v.map(b=>a*b));
const sum=xs=>xs.reduce((a,b)=>a.map((r,i)=>r.map((v,j)=>v+b[i][j])));
for(let n=3;n<=5;n++) for(let seed=1;seed<=5;seed++) for(const seam of [false,true]){
  const aa=Array.from({length:n},(_,i)=>diag(BigInt((i+seed)%4),i===n-1&&seam));
  const w=aa.map((_,i)=>states.map((_,s)=>BigInt(1+((i+seed+2)**2*(s+3)+s**2)%17)));
  const s=w.map(r=>sum(states.map((q,i)=>outer(q,q).map(a=>a.map(b=>b*r[i])))));
  const kernel=(i,q,r)=>mul(mul([states[q]],aa[i]),col(states[r]))[0][0];
  let words=[];
  const go=xs=>{if(xs.length<n){for(let j=0;j<states.length;j++)go([...xs,j]);return;}
  let value=1n;for(let i=0;i<n;i++)value*=w[i][xs[i]]*kernel(i,xs[i],xs[(i+1)%n]);words.push([xs,value]);};go([]);
  const z=tr(prod(s.flatMap((m,i)=>[m,aa[i]])));
  const mass=(prefix)=>words.filter(([p])=>prefix.every((v,i)=>v===p[i])).reduce((s,[_,v])=>s+v,0n);
  eq(z,mass([]));
  const t=prod([aa[0],...s.slice(1).flatMap((b,i)=>[b,aa[i+1]])]);
  for(let b=0;b<states.length;b++){
    const ub=states[b];
    eq(w[0][b]*mul(mul([ub],t),col(ub))[0][0],mass([b]));
    const v=Array(n);v[n-1]=mul(aa[n-1],col(ub));
    for(let i=n-2;i>=1;i--)v[i]=prod([aa[i],s[i+1],v[i+1]]);
    const visit=pre=>{let i=pre.length;
      if(i===n)return;
      const numer=states.map((q,qidx)=>w[i][qidx]*kernel(i-1,pre[i-1],qidx)*mul([q],v[i])[0][0]);
      const total=numer.reduce((a,b)=>a+b,0n);
      for(let q=0;q<states.length;q++){
        ok(numer[q]>0n);
        const next=[...pre,q];eq(numer[q]*mass(pre),total*mass(next));visit(next);
      }
    };visit([b]);
  }
}
const fact=n=>{let r=1n;for(let j=2n;j<=n;j++)r*=j;return r;};
const bound=(x,l,N)=>{
  // tail <= term_{l+1}/(1-x/(l+2)); denominator >= S_l.
  x=BigInt(x);l=BigInt(l);N=BigInt(N);
  const f=fact(l);
  let s=0n; for(let k=0n;k<=l;k++)s+=x**k*(f/fact(k));
  return 4n*N*x**(l+1n)*(l+2n)<=s*(l+1n)*(l+2n-x);
};
{const k=12n,f=fact(k);let s=0n;for(let j=0n;j<=k;j++)s+=15n**j*4n**(k-j)*(f/fact(j));ok(s>36n*4n**k*f);}
ok(bound(30,51,36));
console.log(checks+" exact cyclic-transfer and tail checks");
