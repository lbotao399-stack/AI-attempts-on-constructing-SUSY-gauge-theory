"use strict";
const assert=require('node:assert/strict');
const gcd=(a,b)=>{a=a<0n?-a:a;b=b<0n?-b:b;while(b){[a,b]=[b,a%b]}return a||1n};
const Q=(n,d=1n)=>{n=BigInt(n);d=BigInt(d);if(d<0n){n=-n;d=-d}const g=gcd(n,d);return [n/g,d/g]};
const addq=(a,b)=>Q(a[0]*b[1]+b[0]*a[1],a[1]*b[1]);
const mulq=(a,b)=>Q(a[0]*b[0],a[1]*b[1]);
const negq=a=>[-a[0],a[1]], subq=(a,b)=>addq(a,negq(b));
const leq=(a,b)=>a[0]*b[1]<=b[0]*a[1];
const powq=(a,n)=>Q(a[0]**BigInt(n),a[1]**BigInt(n));
const key=(mask,u=0,v=0)=>mask+256*u+4096*v;
const unpack=k=>[k%256,Math.floor(k/256)%16,Math.floor(k/4096)];
const zero=()=>new Map();
const unit=()=>new Map([[0,Q(1)]]);
const put=(p,k,c)=>{let d=addq(c,p.get(k)||Q(0));if(d[0])p.set(k,d);else p.delete(k)};
const add=(a,b)=>{let p=new Map(a);for(const [k,c] of b)put(p,k,c);return p};
const scale=(a,s)=>{let p=zero();for(const [k,c] of a)put(p,k,mulq(c,s));return p};
const parity=(a,b)=>{let n=0;for(let i=0;i<8;i++)if((a>>i)&1)for(let j=0;j<i;j++)n+=(b>>j)&1;return n&1};
const mul=(a,b)=>{let p=zero();for(const [ka,ca] of a){const [ma,ua,va]=unpack(ka);for(const [kb,cb] of b){const [mb,ub,vb]=unpack(kb);if(ma&mb)continue;let s=mulq(ca,cb);if(parity(ma,mb))s=negq(s);put(p,key(ma|mb,ua+ub,va+vb),s)}}return p};
const exp=(a)=>{let p=unit(),r=unit();for(let n=1;n<=4;n++){r=scale(mul(r,a),Q(1,n));p=add(p,r)}return p};
const log=(a)=>{let b=add(a,scale(unit(),Q(-1))),p=zero(),r=unit();for(let n=1;n<=4;n++){r=mul(r,b);p=add(p,scale(r,Q(n&1?1:-1,n)))}return p};
const avg=(as,ws)=>{let p=zero(),N=ws.reduce((a,b)=>a+b,0);as.forEach((a,i)=>{p=add(p,scale(a,Q(ws[i],N)))});return p};
const collapse=a=>{let p=zero();for(const [k,c] of a)put(p,unpack(k)[0],c);return p};
const eq=(a,b)=>assert.equal(add(a,scale(b,Q(-1))).size,0);
let seed=1701;const rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%n};
const coeff=(a,m)=>a.get(m)||Q(0), grade=m=>m.toString(2).split('1').length-1;
const make=(i,j,c,u=0,v=0)=>new Map([[key((1<<i)|(1<<j),u,v),Q(c)]]);
let counts=[0,0,0,0];
for(let trial=0;trial<80;trial++){
  // Original retained 0..3, original additional source 4..7; one shared
  // local Haar-sign surrogate for exact exterior-algebra ordering only.
  let ref=zero();for(let i=0;i<4;i++)for(let j=i+1;j<4;j++)ref=add(ref,make(i,j,rnd(5)-2));
  let all=[],marked=[],ws=[];
  for(let z=0;z<3;z++){
    let D=zero(),C1=zero(),C2=zero();
    for(let i=0;i<8;i++)for(let j=i+1;j<8;j++){let c=rnd(7)-3;if(i<4&&j<4)D=add(D,make(i,j,c,1,0));else if(i<4)C1=add(C1,make(i,j,c,0,1));else C2=add(C2,make(i,j,c,0,2))}
    let w=1+rnd(4);
    for(const h of [-1,1]){
      const flip=p=>{let a=zero();for(const [k,c] of p)put(a,k,(grade(unpack(k)[0]&0b00110000)&1)?mulq(c,Q(h)):c);return a};
      const A=add(add(D,flip(C1)),flip(C2));marked.push(exp(A));all.push(add(ref,collapse(A)));ws.push(w);
      eq(exp(A),mul(mul(exp(D),exp(flip(C1))),exp(flip(C2))));
    }
  }
  const original=log(avg(all.map(exp),ws));
  const result=add(ref,collapse(log(avg(marked,ws))));
  eq(original,result);counts[0]++;
  // Full quartic covariance, not merely mixed-only sectors.
  let m1=avg(all,ws);
  function cov(a,b){return subq(Qavg(all.map(x=>mulq(coeff(x,a),coeff(x,b))),ws),mulq(coeff(m1,a),coeff(m1,b)))}
  for(let i=0;i<8;i++)for(let j=i+1;j<8;j++)for(let k=j+1;k<8;k++)for(let l=k+1;l<8;l++){
    let ab=(1<<i)|(1<<j),cd=(1<<k)|(1<<l),ac=(1<<i)|(1<<k),bd=(1<<j)|(1<<l),ad=(1<<i)|(1<<l),bc=(1<<j)|(1<<k);
    let w=addq(subq(cov(ab,cd),cov(ac,bd)),cov(ad,bc));assert.deepEqual(coeff(original,ab|cd),w);counts[1]++;
  }
  // Verify marker grades and pure retained extraction.
  for(const [k,c] of log(avg(marked,ws))){const [m,u,v]=unpack(k);assert.equal(v,grade(m&0xf0));assert.equal(grade(m)%2,0);if(v===0)assert.equal(grade(m),2*u);counts[2]++}
}
function Qavg(as,ws){let s=Q(0),D=ws.reduce((a,b)=>a+b,0);as.forEach((a,i)=>{s=addq(s,mulq(a,Q(ws[i],D)))});return s}
// Explicit shared-H negative control: each quadratic averages zero, their
// joint degree-four does not. This control is NOT a physical SU(2) integral.
const A=make(0,4,1),B=make(1,5,1),C=add(A,B);
const joint=log(avg([exp(C),exp(scale(C,Q(-1)))],[1,1]));
assert.deepEqual(coeff(joint,0b00110011),Q(-1));
eq(avg([C,scale(C,Q(-1))],[1,1]),zero());
for(let z=0;z<1000;z++){
  let s=Q(1+rnd(9),10),R=Q(2+rnd(4)),r1=Q(rnd(10)),r2=Q(rnd(10));
  assert(leq(addq(mulq(s,r1),mulq(powq(s,2),r2)),mulq(s,addq(r1,r2))));
  let n=rnd(6),m=rnd(7),k=rnd(n+1),a=Q(1+rnd(8));
  let C=mulq(mulq(powq(R,n),powq(s,m)),a);
  assert(leq(mulq(powq(s,m),a),C));
  assert(leq(mulq(powq(R,k),a),mulq(powq(R,n),a)));
  counts[3]++;
}
console.log("PASS exact full marker/exterior identities, three-match quartic, degree and reserve:",counts,"plus shared-H negative control");
