import assert from 'node:assert/strict';

let checks = 0;
const check = (a,b) => { assert.equal(String(a),String(b)); checks++; };
const yes = x => { assert.ok(x); checks++; };
const abs=x=>x<0n?-x:x;
function gcd(a,b){ a=abs(a); b=abs(b); while(b) [a,b]=[b,a%b]; return a; }
class Q{
  constructor(n,d=1n){ n=BigInt(n); d=BigInt(d); assert.ok(d!==0n);
    if(d<0n){n=-n;d=-d;} const g=gcd(n,d);this.n=n/g;this.d=d/g;
  }
  add(b){return new Q(this.n*b.d+b.n*this.d,this.d*b.d);}
  sub(b){return new Q(this.n*b.d-b.n*this.d,this.d*b.d);}
  mul(b){return new Q(this.n*b.n,this.d*b.d);}
  div(b){return new Q(this.n*b.d,this.d*b.n);}
  toString(){return this.n+'/'+this.d;}
}
const q=(n,d)=>new Q(n,d), z=q(0), two=q(2);
const sum=(arr)=>arr.reduce((x,y)=>x.add(y),z);
const scale=(a,b)=>a.map(x=>x.mul(b));
const dot=(u,v)=>sum(u.map((x,i)=>x.mul(v[i])));
const vecsub=(a,b)=>a.map((x,i)=>x.sub(b[i]));
const weighted=(data,weights)=>data[0].map((_,j)=>sum(data.map((d,i)=>d[j].mul(weights[i]))));
const transpose=x=>x[0].map((_,i)=>x.map(r=>r[i]));
const matmul=(a,b)=>a.map(r=>transpose(b).map(c=>dot(r,c)));
const tr=a=>sum(a.map((r,i)=>r[i]));
function cov(Y,p,center){
 const D=Y.map(y=>vecsub(y,center));
 return center.map((_,a)=>center.map((_,b)=>sum(D.map((d,i)=>p[i].mul(d[a]).mul(d[b])))));
}
const quad=(B,z)=>dot(z,B.map(r=>dot(r,z)));
const B=[[0,1,2],[1,-2,0],[2,0,-1]].map(r=>r.map(x=>q(x)));
const dirs=[[1,0,0],[0,1,0],[0,0,1],[2,3,-2],[-1,4,3]].map(r=>r.map(x=>q(x)));
function fixture(n,seed,flat=false,half=false){
 let R=[],A=[],F=[];
 for(let x=0;x<n;x++){
  const i=half?x%(n/2):x;
  let f=[(i*i+7*seed*i+3)%27-13,(13*i+seed+i*i*i)%31-15,(i*i+seed*seed*i+2)%29-14];
  let s=flat? 9 : f.reduce((a,v,j)=>a+(j+1)*Math.abs(v),0);
  if(!flat && (i+3*seed)%11===0){f=[0,0,0];s=0;}
  F.push(f.map(x=>q(x))); A.push(q(s)); R.push(f.map(v=>s?q(v,s):z));
 }
 return {R,A,F,n};
}
const cosets=(f,r)=>{
 const {R,A,F,n}=f,k=n/r, total=sum(A), Aout=[], Rout=[], Cout=[];
 let p=A.map(x=>x.div(total)), c=weighted(R,p);
 for(let j=0;j<k;j++){
  const ids=Array.from({length:r},(_,m)=>j+m*k), a=sum(ids.map(i=>A[i]));
  const f=F[0].map((_,d)=>sum(ids.map(i=>F[i][d])));
  Aout.push(a.div(q(r))); Cout.push(a.div(total));
  Rout.push(a.n?scale(f,q(1).div(a)):f.map(_=>z));
 }
 return {Aout,Rout,Cout,p,c, total};
};
let negativeReaderSeen=false, mismatchSeen=false, rankContractionSeen=false;
for(const n of [4,6,8,12,18,24,36])for(let seed=1;seed<=16;seed++){
 const f=fixture(n,seed,seed%4===0,seed%3===0);
 const raw=cosets(f,1), Sraw=cov(f.R,raw.p,raw.c);
 for(let r=1;r<=n;r++) if(n%r===0){
  const k=n/r, {Aout,Rout,Cout,p,c,total}=cosets(f,r);
  for(let i=0;i<3;i++)check(weighted(Rout,Cout)[i],c[i]);
  const SumOfWeight=sum(Cout); check(SumOfWeight,q(1));
  const wrong=weighted(Array.from({length:n},(_,i)=>weighted(Array.from({length:r},(_,h)=>f.R[(i+h*k)%n]), Array.from({length:r},()=>q(1,r)))),p);
  if(wrong.some((x,i)=>String(x)!==String(c[i])))mismatchSeen=true;
  const S=cov(Rout,Cout,c);
  for(const d of dirs){
   const g=f.F.map((v,i)=>dot(d,vecsub(v,scale(c,f.A[i]))));
   check(sum(g),z);
   const hg=Array.from({length:k},(_,j)=>sum(Array.from({length:r},(_,m)=>g[j+m*k])).div(q(r)));
   const a=total.div(q(n));
   const energy=sum(hg.map(x=>x.mul(x))).div(q(k));
   const identity=sum(hg.map((x,j)=>Aout[j].n?x.mul(x).div(Aout[j]):z)).div(q(k));
   check(quad(S,d).mul(a),identity);
   // Sum of squared surviving DFT amplitudes, by cyclic root orthogonality:
   // the Fourier sum selection forces indices to agree modulo k.
   const cyclic=sum(g.map((x,i)=>sum(Array.from({length:r},(_,m)=>x.mul(g[(i+m*k)%n]))))).mul(q(k,n*n));
   check(energy,cyclic);
   yes(quad(Sraw,d).sub(quad(S,d)).n>=0n);
   if(quad(Sraw,d).sub(quad(S,d)).n>0n)rankContractionSeen=true;
   const positive=Aout.filter(x=>x.n>0n).sort((a,b)=>a.sub(b).n<0n?-1:1);
   if(positive.length===k){
    yes(identity.sub(energy.div(positive.at(-1))).n>=0n);
    yes(energy.div(positive[0]).sub(identity).n>=0n);
   }
  }
  const theta=quad(B,c);
  if(theta.n<0n)negativeReaderSeen=true;
  const y=Rout.map(x=>B.map(row=>dot(row,x)));
  const products=Rout.map(x=>y.map(y1=>dot(x,y1)));
  const exact1=sum(products.map((row,i)=>dot(row,Cout).mul(Cout[i])));
  const exact2=sum(products.map((row,i)=>dot(row.map(x=>x.mul(x)),Cout).mul(Cout[i])));
  check(exact1,theta);
  const BS=matmul(B,S);
  const theory=two.mul(quad(S,B.map(row=>dot(row,c)))).add(tr(matmul(BS,BS)));
  check(exact2.sub(theta.mul(theta)),theory);
  const BSraw=matmul(B,Sraw), trRaw=tr(matmul(BSraw,BSraw));
  yes(trRaw.sub(tr(matmul(BS,BS))).n>=0n);
 }
}
yes(negativeReaderSeen);yes(mismatchSeen);yes(rankContractionSeen);
console.log({checks, negativeReaderSeen,mismatchSeen,rankContractionSeen});
