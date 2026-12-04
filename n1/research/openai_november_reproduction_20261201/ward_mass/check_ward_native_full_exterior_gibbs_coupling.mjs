import assert from 'node:assert/strict';
let checks=0;
const eq=(a,b)=>{assert.equal(a,b);checks++},ok=a=>{assert.ok(a);checks++};
const abs=x=>x<0n?-x:x;
const gcd=(a,b)=>b?gcd(b,a%b):abs(a);
class Q{
 constructor(n,d=1n){n=BigInt(n);d=BigInt(d);if(d<0n){n=-n;d=-d;}const g=gcd(n,d);this.n=n/g;this.d=d/g;}
 add(x){return new Q(this.n*x.d+x.n*this.d,this.d*x.d)}
 neg(){return new Q(-this.n,this.d)}
 sub(x){return this.add(x.neg())}
 mul(x){return new Q(this.n*x.n,this.d*x.d)}
 div(x){return new Q(this.n*x.d,this.d*x.n)}
 abs(){return new Q(abs(this.n),this.d)}
 cmp(x){return Math.sign(Number(this.n*x.d-this.d*x.n))}
 print(){return this.n+"/"+this.d}
}
const z=new Q(0n),o=new Q(1n),sum=a=>a.reduce((x,y)=>x.add(y),z),min=(x,y)=>x.cmp(y)<=0?x:y,
 tv=(p,q)=>sum(p.map((x,i)=>x.sub(q[i]).abs())).div(new Q(2));
const conv=(a,b)=>{const c=Array.from({length:a.length+b.length-1},()=>z);for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)c[i+j]=c[i+j].add(a[i].mul(b[j]));return c};
const evalp=(a,x)=>a.reduceRight((acc,c)=>acc.mul(x).add(c),z);
for(let D=1;D<=12;D++){
 const xs=Array.from({length:D+1},(_,i)=>new Q(2*i-D,D));
 const l=xs.map((x,i)=>xs.reduce((p,y,j)=>i===j?p:conv(p,[y.neg().div(x.sub(y)),o.div(x.sub(y))]),[o]));
 for(let i=0;i<=D;i++){
  ok(sum(l[i].map(v=>v.abs())).cmp(new Q(BigInt(D)**BigInt(D)))<=0);
  for(let j=0;j<=D;j++)eq(evalp(l[i],xs[j]).print(),(i===j?o:z).print());
 }
 for(let a=1;a<=64;a++){
  const f=Array.from({length:D+1},(_,j)=>new Q(((a+1)*(j+7)*(j+9))%33-16));
  for(let k=0;k<=D;k++)eq(sum(l.map((p,i)=>p[k].mul(evalp(f,xs[i])))).print(),f[k].print());
 }
}
const prob=v=>{const s=v.reduce((x,y)=>x+y,0n);return v.map(x=>new Q(x,s));};
const prMin=(p,q)=>sum(p.map((x,i)=>min(x,q[i])));
const prod=(p,q)=>p.flatMap(x=>q.map(y=>x.mul(y)));
for(let f=1;f<=27;f++){
 // Two opposite rows with moving zeros; four bin sweep on two sites.
 const n=4,joint=(x,y)=>BigInt((1+((x+y+f)%7))*(1+((2*x+f*y)%11))*((x+3*y+f)%5));
 const wx=Array.from({length:n*n},(_,i)=>joint(i%n,Math.floor(i/n)));
 const idx=wx.flatMap((w,j)=>w>0n?[j]:[]);
 const pi=prob(wx);
 const pcond=Array.from({length:n},(_,y)=>prob(Array.from({length:n},(_,x)=>joint(x,y))));
 const qcond=Array.from({length:n},(_,x)=>prob(Array.from({length:n},(_,y)=>joint(x,y))));
 let g0=o;
 for(let x=0;x<n;x++)for(let y=0;y<n;y++)for(const ps of [pcond,qcond]){
  const over=prMin(ps[x],ps[y]);eq(over.print(),o.sub(tv(ps[x],ps[y])).print());g0=min(g0,over);
 }
 const K=Array.from({length:n*n},(_,i)=>Array.from({length:n*n},(_,j)=>pcond[Math.floor(i/n)][j%n].mul(qcond[j%n][Math.floor(j/n)])));
 for(let j=0;j<n*n;j++)eq(sum(K.map((e,i)=>e[j].mul(pi[i]))).print(),pi[j].print());
 const cap=o.sub(g0.mul(g0));
 for(const i of idx)for(const j of idx){
  ok(tv(K[i],K[j]).cmp(cap)<=0);
  const dst=tv(K[i],pi),dst2=tv(K[j],pi);
  ok(tv(prod(K[i],K[j]),prod(pi,pi)).cmp(dst.add(dst2))<=0);
 }
}
console.log({checks});
