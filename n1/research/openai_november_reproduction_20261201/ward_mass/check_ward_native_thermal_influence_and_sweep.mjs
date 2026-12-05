import assert from "node:assert/strict";
let checks=0;
function ok(x){assert.ok(x);checks++;}
function gcd(a,b){a=a<0n?-a:a;b=b<0n?-b:b;while(b)[a,b]=[b,a%b];return a;}
class Q{
 constructor(a,b=1n){a=BigInt(a);b=BigInt(b);if(b<0n){b=-b;a=-a;}assert.ok(b>0n);const c=gcd(a,b);this.a=a/c;this.b=b/c;}
 add(x){return new Q(this.a*x.b+x.a*this.b,this.b*x.b);}
 neg(){return new Q(-this.a,this.b);}
 sub(x){return this.add(x.neg());}
 mul(x){return new Q(this.a*x.a,this.b*x.b);}
 div(x){return new Q(this.a*x.b,this.b*x.a);}
 abs(){return this.a<0n?this.neg():this;}
 le(x){return this.a*x.b<=x.a*this.b;}
 max(x){return this.le(x)?x:this;}
 min(x){return this.le(x)?this:x;}
 eq(x){return this.a===x.a&&this.b===x.b;}
}
const z=new Q(0),o=new Q(1),half=new Q(1,2),S=a=>a.reduce((s,v)=>s.add(v),z),q=a=>new Q(a);
const dot=(x,y)=>S(x.map((v,i)=>v.mul(y[i]))), pos=x=>x.max(z);
for(let seed=1;seed<=512;seed++){
 const n=6,m=4,w0=Array.from({length:n},(_,i)=>q((seed*13+i*16)%17+1)),wn=S(w0),w=w0.map(v=>v.div(wn));
 const f=Array.from({length:m},(_,j)=>Array.from({length:n},(_,i)=>q(((seed+2*i)*(1+3*j)+i*7)%23-11)));
 const g=seed%16===1?f.map((r,j)=>r.map(v=>v.mul(q(j%2?-7:7)))):f.map((r,j)=>r.map((v,i)=>v.add(q((i*i+seed*i*j+2*j)%9-4))));
 const lam=Array.from({length:m},(_,j)=>q(j+1));
 const mark=rows=>Array.from({length:n},(_,i)=>S(rows.map((r,j)=>r[i].abs().mul(lam[j]))));
 const a=mark(f),b=mark(g),a0=dot(a,w),b0=dot(b,w);
 const gram=(x,y)=>S(x.map((r,j)=>dot(w,r.map((v,i)=>v.mul(y[j][i]))).abs().mul(lam[j]).mul(lam[j])));
 const X=gram(f,f),Y=gram(g,g),C=gram(f,g),c=C.a===0n?o:C.div(Y);
 const m1=dot(w,a.map((v,i)=>v.sub(c.mul(b[i])).abs()));
 const res=X.sub(q(2).mul(c).mul(C)).add(c.mul(c).mul(Y));
 const tv=half.mul(dot(w,a.map((v,i)=>v.div(a0).sub(b[i].div(b0)).abs())));
 ok(m1.mul(m1).le(q(m).mul(res)));
 ok(tv.le(m1.div(a0.max(c.mul(b0)))));
 ok(X.div(a.reduce((p,v)=>p.max(v),z)).le(a0));
 if(seed%16===1)ok(res.eq(z)&&tv.eq(z));
 const v=Array.from({length:n},(_,i)=>q(i-3)),p=w.map((u,i)=>u.mul(b[i]).div(b0)),mu=dot(p,v);
 const varp=dot(p,v.map(x=>x.sub(mu).mul(x.sub(mu))));
 const maxB=b.reduce((p,v)=>p.max(v),z);
 for(let x=-2;x<=2;x++){
  const e=dot(w,v.map(y=>y.sub(q(x)).mul(y.sub(q(x)))));
  ok(varp.le(maxB.mul(e).div(b0)));
 }
}
for(let seed=1;seed<=36;seed++){
 const L=3,n=1<<L,bit=(x,j)=>(x>>j)&1;
 const raw=Array.from({length:n},(_,i)=>q(70+(i*i+7*seed*i+5*i)%11));
 const tot=S(raw),pi=raw.map(x=>x.div(tot));
 const p=(x,i)=>{let r=x&~(1<<i);return pi[r+(1<<i)].div(pi[r].add(pi[r+(1<<i)]));};
 const e=(seed%2===0)?new Q(1,8):z;
 const nu=pi.map((v,i)=>v.mul(q(4+i%3)));const s=S(nu);for(let i=0;i<n;i++)nu[i]=nu[i].div(s);
 const R=nu.map((v,i)=>v.div(pi[i])).reduce((a,b)=>a.max(b),z);
 const G=x=> e.a===0n || x!==3;
 const C=Array.from({length:L},(_,i)=>Array.from({length:L},(_,j)=>i===j?z:Array.from({length:n},(_,x)=>p(x,i).sub(p(x^(1<<j),i)).abs()).reduce((a,b)=>a.max(b),z)));
 const eps=S(pi.filter((_,i)=>!G(i))).mul(o.add(R));
 const ro=Array.from({length:L},(_,i)=>q(seed%3+i+1));
 let joint=Array.from({length:n},(_,x)=>Array.from({length:n},(_,y)=>nu[x].mul(pi[y])));
 let d=Array.from({length:L},()=>o);
 const L1=Array.from({length:L},(_,i)=>S(pi.map((_,x)=>S(joint[x].map((v,y)=>bit(x,i)!==bit(y,i)?v:z)))));
 for(let i=0;i<L;i++)ok(L1[i].le(d[i]));
 for(let sweep=0;sweep<4;sweep++)for(let i=0;i<L;i++){
  const cand=Array.from({length:n},()=>Array.from({length:n},()=>z));
  let bad=z;
  for(let x=0;x<n;x++)for(let y=0;y<n;y++){
   if(!G(x)||!G(y))bad=bad.add(joint[x][y]);
   const a=p(x,i),b=p(y,i),pr=[o.sub(a.max(b)),pos(b.sub(a)),pos(a.sub(b)),a.min(b)];
   ok(S(pr).eq(o));ok(pr[1].add(pr[2]).eq(a.sub(b).abs()));
   const x0=x&~(1<<i),y0=y&~(1<<i);
   for(let j=0;j<4;j++){const X=x0+((j>>1)<<i),Y=y0+((j&1)<<i);cand[X][Y]=cand[X][Y].add(joint[x][y].mul(pr[j]));}
  }
  ok(bad.le(eps));
  joint=cand;
  d[i]=dot(C[i],d).add(eps).min(o);
  for(let j=0;j<L;j++){
   const ab=S(pi.map((_,x)=>S(joint[x].map((v,y)=>bit(x,j)!==bit(y,j)?v:z))));
   ok(ab.le(d[j]));
  }
  const stat=Array.from({length:n},(_,y)=>S(joint.map(r=>r[y])));
  for(let j=0;j<n;j++)ok(stat[j].eq(pi[j])&&S(joint[j]).le(R.mul(pi[j])));
  const f=x=>S(ro.map((v,j)=>v.mul(q(bit(x,j)))));
  const nuMean=S(joint.map((row,x)=>S(row).mul(f(x)))),piMean=S(pi.map((v,j)=>v.mul(f(j))));
  ok(nuMean.sub(piMean).abs().le(dot(ro,d)));
  // Signed product from two independent histories, with both coordinate bounds.
  const x0=S(ro);
  ok(nuMean.mul(nuMean).sub(piMean.mul(piMean)).abs().le(q(2).mul(x0).mul(dot(ro,d))));
 }
}
console.log({checks,markFixtures:512,orderedGibbsFixtures:36});
