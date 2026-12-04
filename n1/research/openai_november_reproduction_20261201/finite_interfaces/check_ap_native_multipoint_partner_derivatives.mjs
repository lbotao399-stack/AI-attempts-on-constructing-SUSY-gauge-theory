// Exact rational checks for native multipoint tangential insertions.
const gcd=(a,b)=>b?gcd(b,a%b):a<0n?-a:a;
const Q=(a,b=1n)=>{a=BigInt(a);b=BigInt(b);if(b<0n){a=-a;b=-b}let d=gcd(a,b);return[a/d,b/d]};
const add=([a,b],[c,d])=>Q(a*d+b*c,b*d),neg=([a,b])=>Q(-a,b),sub=(a,b)=>add(a,neg(b));
const mul=([a,b],[c,d])=>Q(a*c,b*d),div=([a,b],[c,d])=>Q(a*d,b*c),pow=([a,b],n)=>Q(a**BigInt(n),b**BigInt(n));
const cmp=([a,b],[c,d])=>a*d-b*c,abs=([a,b])=>Q(a<0n?-a:a,b),zero=Q(0),one=Q(1),two=Q(2);
let count=0;const ck=x=>{if(!x)throw Error('exact multipoint partner replay');count++};
for(let n=0;n<128;n++){
 const l=[Q(31+n%7,40),Q(23+n%5,39),Q(1+n%3,5)];
 const taus=l.map(p=>l.map(q=>div(sub(q,p),add(q,p))));
 const marks=Array.from({length:4},(_,k)=>l.map((_,i)=>l.map((_,j)=>Q(((i+j+3)*(i+j+3*k+5)+i*j*(n+1)+n)%13-6))));
 const js=marks.map(A=>A.map((r,i)=>r.map((x,j)=>mul(x,taus[i][j]))));
 for(let k=0;k<4;k++)for(let i=0;i<3;i++)for(let j=0;j<3;j++){
  ck(cmp(js[k][i][j],neg(js[k][j][i]))===0n);
  ck(cmp(mul(sub(marks[k][i][j],js[k][i][j]),l[j]),mul(l[i],add(marks[k][i][j],js[k][i][j])))===0n);
 }
 for(const ks of [[0],[0,2],[1,2,3],[0,1,2,3]]){
  let fromWord=zero,fromMultipliers=zero,globalNorm=zero,truncationNorm=zero;
  for(let r=0;r<81;r++){
   const x=Array.from({length:4},(_,i)=>Math.floor(r/3**i)%3);
   const A=x.map((v,i)=>marks[i][v][x[(i+1)%4]]), J=x.map((v,i)=>js[i][v][x[(i+1)%4]]),
         t=x.map((v,i)=>taus[v][x[(i+1)%4]]);
   const d=x.map((v,i)=>pow(l[x[(i+1)%4]],i+1)).reduce(mul,one);
   const base=mul(d,A.reduce(mul,one)), direct=mul(d,A.map((s,i)=>ks.includes(i)?mul(two,J[i]):s).reduce(mul,one));
   const weights=ks.map(i=>mul(two,t[i])),prod=weights.reduce(mul,one);
   fromWord=add(fromWord,direct);fromMultipliers=add(fromMultipliers,mul(base,prod));
   // 2 atanh(t) is enclosed by an exact rational truncated series.
   // Bound the termwise product defect against the linear multiplier,
   // including the case of zero gap, by the telescoping product envelope.
   const h=ks.map(i=>{const z=t[i],u=pow(z,2);let v=zero;
     for(let j=0;j<=5;j++)v=add(v,div(mul(two,pow(z,2*j+1)),Q(2*j+1)));
     const e=div(mul(two,pow(abs(z),3)),mul(Q(3),sub(one,u)));
     ck(cmp(abs(sub(v,mul(two,z))),e)<=0n);return [v,e];});
   const trunc=h.map(e=>e[0]).reduce(mul,one);
   let bd=zero;
   h.forEach((e,i)=>{let q=e[1]; for(let j=0;j<h.length;j++)if(j!==i)q=mul(q,add(abs(weights[j]),h[j][1]));bd=add(bd,q);});
   ck(cmp(abs(sub(trunc,prod)),bd)<=0n);
   globalNorm=add(globalNorm,mul(abs(base),bd));truncationNorm=add(truncationNorm,mul(base,trunc));
  }
  ck(cmp(fromWord,fromMultipliers)===0n);
  ck(cmp(abs(sub(truncationNorm,fromWord)),globalNorm)<=0n);
 }
}
console.log(count+" exact signed transfer, mixed insertion and product-error checks");
