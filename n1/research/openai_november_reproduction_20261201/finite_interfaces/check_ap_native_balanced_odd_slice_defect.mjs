// Exact rational AP involution, one-read identity and full six-slot CAR replay.
let ncheck=0;const ck=x=>{if(!x)throw Error("slice defect replay");ncheck++};
const p=(x,n)=>x**BigInt(n);
for(let N=5;N<=28;N++)for(let a=1n;a<=7n;a++)for(let b=1n;b<=a;b++){
 const x=a*a,y=b*b,Z=p(x,N)+p(y,N), c=j=>p(x,N-j)*p(y,j)+p(y,N-j)*p(x,j);
 // H is the odd swap and D=T^{-1/2} H T^{1/2}; off-diagonal entries b/a,a/b.
 const den=4n*x*y, ap=p(x+y,2),bp=p(x-y,2);
 ck(ap-bp===den);ck(c(0)===Z);ck(c(1)<=Z);
 ck(x*b*b*y*a*a===x*x*y*y);
 // DD† diagonals y/x and x/y; contraction is exactly the one-clock H read.
 ck(p(x,N-1)*y+p(y,N-1)*x===c(1));
 for(let j=1;j<N;j++){
  ck(c(j)===c(N-j));
  ck(ap*c(j)-bp*c(j)===den*c(j));
  ck(c(j)*p(Z,j-1)>=p(c(1),j));
  ck(ap*c(j)*p(Z,j-1)>=den*p(c(1),j));
 }
}
// CAR tape using d_i numbered 0..2, d_i† numbered 3..5.
// Each nontrivial normal-order inversion nests a canonical contact.
const sortmemo=new Map();
function anti(w){
 const key=w.join(",");if(sortmemo.has(key))return sortmemo.get(key);
 const a=w.findIndex((v,i)=>v>=3&&w[i+1]<3);
 let out;
 if(a<0) out=[[1n,w]];
 else {
  const s=w.slice(),[i,j]=s.slice(a,a+2);[s[a],s[a+1]]=[s[a+1],s[a]];
  out=anti(s).map(([z,v])=>[-z,v]);
  if(i-3===j)out=out.concat(anti(w.slice(0,a).concat(w.slice(a+2))));
 }
 sortmemo.set(key,out);return out;
}
function action(w,state){
 let k=state,b=1n;
 for(let j=w.length-1;j>=0;j--){
  const d=w[j]%3,jbit=1<<d,on=(k&jbit)!==0,cre=w[j]>=3;
  if(cre===on)return [k,0n];
  let par=0;for(let l=0;l<d;l++)if(k&(1<<l))par^=1;
  if(par)b=-b;
  k^=jbit;
 }
 return [k,b];
}
let seed=2476;const next=()=>{seed=(1664525*Math.imul(seed,1)+1013904223)>>>0;return seed};
for(let j=0;j<96;j++){
 const X=Array.from({length:3},(_,i)=>[[2n+(BigInt(next()>>>14)%5n),i],[BigInt(next()>>>13)%7n-3n,3+(next()>>>17)%3]]);
 const adj=X.slice().reverse().map(a=>a.map(([z,o])=>[z,(o+3)%6]));
 let mon=[[1n,[]]];
 for(const row of X.concat(adj))mon=mon.flatMap(([z,w])=>row.map(([c,o])=>[c*z,[...w,o]]));
 for(let r=0;r<8;r++){
  const lhs=Array(8).fill(0n), rhs=Array(8).fill(0n);
  for(const [z,w] of mon){
   const [i,l]=action(w,r);lhs[i]+=z*l;
   for(const [v,w2] of anti(w)){const [k,a]=action(w2,r);rhs[k]+=z*v*a;}
  }
  ck(lhs.every((v,i)=>v===rhs[i]));
 }
}
console.log(ncheck+" exact AP involution, slice equality, macro lower and canonical CAR sign comparisons");