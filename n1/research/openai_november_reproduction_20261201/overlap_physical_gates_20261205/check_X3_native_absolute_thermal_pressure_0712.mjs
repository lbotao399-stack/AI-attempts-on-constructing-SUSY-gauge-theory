// Exact total-degree center kernel and normalized AP dyadic log shell costs.
const g=(a,b)=>b?g(b,a%b):(a<0n?-a:a);
const q=(a,b=1n)=>{const c=g(a,b);return [a/c,b/c];};
const add=([a,b],[c,d])=>q(a*d+b*c,b*d);
const mul=([a,b],[c,d])=>q(a*c,b*d);
const Z=q(0n),U=q(1n);
const P=[[U],[Z,U]];
for(let n=1;n<8;n++){
 const a=Array(n+2).fill(Z),b=q(BigInt(2*n+1),BigInt(n+1)),c=q(-BigInt(n),BigInt(n+1));
 P[n].forEach((v,j)=>a[j+1]=add(a[j+1],mul(b,v)));
 P[n-1].forEach((v,j)=>a[j]=add(a[j],mul(c,v)));
 P.push(a);
}
let checks=0;const check=b=>{if(!b)throw Error("total-degree replay");checks++;};
const seq=(d,k)=>d===0?[[]]:Array.from({length:k+1},(_,j)=>seq(d-1,k-j).map(x=>[j,...x])).flat();
const mom=(p,j)=>P[p].reduce((a,v,k)=>(k+j)%2?a:add(a,mul(v,q(1n,BigInt(1+k+j)))),Z);
const binom=(n,k)=>{let a=1n;for(let j=1;j<=k;j++)a=a*BigInt(n-k+j)/BigInt(j);return a;};
for(let d=1;d<=5;d++)for(let k=0;k<=6;k++){
 const A=seq(d,k);
 check(BigInt(A.length)===binom(d+k,k));
 for(const b of A){
   let ret=Z;for(const a of A){let t=U;
     for(let i=0;i<d&&t[0];i++)t=mul(t,mul(q(BigInt(2*a[i]+1)),mul(P[a[i]][0],mom(a[i],b[i]))));
     ret=add(ret,t);
   }
   check(ret[0]===(b.every(x=>x===0)?1n:0n));
 }
}
for(let k=0;k<100;k++)check(BigInt(2*k+1)<=3n**BigInt(k));
for(let j=1;j<=90;j++){
  // sum_{l=0}^j (l+1)16^{-l} dwarfs neither volume nor a new cutoff-dependent exponent.
  let u=0n;for(let l=0;l<=j;l++)u+=BigInt(l+1)*16n**BigInt(j-l);
  check(u*225n<=256n*16n**BigInt(j));
}
console.log(`${checks} exact total-degree Legendre and dyadic-shell checks passed.`);
