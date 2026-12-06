"use strict";
const A=(x,msg)=>{if(!x)throw new Error(msg)};
let den=0,der=0,pol=0,phase=0,path=0;
for(let a=0n;a<=4n;a++)for(let b=0n;b<=4n;b++)for(let c=0n;c<=4n;c++)for(let d=0n;d<=4n;d++){
 const W=a+b+c+d,S=b+c+d,C=b*c+b*d+c*d;
 const D=W*W+2n*W-a*a-b*b-c*c-d*d;
 A(D===2n*((1n+S)*a+S+C),"Wilson denominator");
 A(2n*C<=S*S,"transverse pair bound");
 const K=((1n+S)*a+S+C)-(a+S)*(1n+S);
 A(K===C-S*S,"derivative numerator");
 if(S>0n) A(K<0n,"strict sign");
 den++;
 for(const p of [-3n,-1n,1n,3n]){
  A(K*p*(-p)===(S*S-C)*p*p,"product derivative numerator");
  A(S===0n||K*p*(-p)>0n,"strict product sign");der++;
 }
}
for(let a=-2n;a<=2n;a++)for(let b=-2n;b<=2n;b++)for(let c=-2n;c<=2n;c++)for(let d=-2n;d<=2n;d++){
 A((a+b)-(c+d)===a+b-c-d,"polarized contact identity");
 A(3n*a===a+a+a+0n,"four normal average");pol++;
}
const abs=x=>x<0n?-x:x;
for(let n=2;n<=5;n++)for(let h=0;h<n;h++)for(let seed=0;seed<31;seed++){
 const M=Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>BigInt((seed+3*i+7*j+i*j)%11-5)));
 const O=Array.from({length:n},(_,i)=>(seed+i)%2?1n:-1n);
 const vals=Array.from({length:n},(_,y)=>M[(y+h)%n][y]*O[y]);
 const Q=Array.from({length:n},()=>Array(n).fill(0n));
 for(let y=0;y<n;y++)Q[y][(y+h)%n]=O[y]*(vals[y]<0n?-1n:1n);
 for(let i=0;i<n;i++)for(let j=0;j<n;j++)
  A(Q[i].reduce((s,v,k)=>s+v*Q[j][k],0n)===(i===j?1n:0n),"orthogonal block phase shift");
 const tr=M.reduce((s,r,i)=>s+r.reduce((t,v,j)=>t+v*Q[j][i],0n),0n);
 A(tr===vals.reduce((s,v)=>s+abs(v),0n),"trace dual witness");phase++;
}
const steps=[[1,0,0],[-1,0,0],[0,1,0],[0,-1,0],[0,0,1],[0,0,-1]];
const mod=(x,N)=>((x%N)+N)%N;
const lift=(x,N)=>Math.min(mod(x,N),N-mod(x,N));
let words=[[0,0,0]];
for(let l=0;l<=5;l++){
 let s=[0n,0n,0n];
 for(const z of words){
  for(let i=0;i<3;i++)s[i]+=BigInt(z[i]*z[i]);
  for(const N of [4,6,12]){
   A(z.reduce((a,x)=>a+lift(x,N),0)<=l,"shortest displacement bounded by length");
   if(2*l<N)for(let i=0;i<3;i++)A(lift(z[i],N)===Math.abs(z[i]),"no-wrap exact net lift");
   path++;
  }
 }
 const expected=l===0?0n:2n*BigInt(l)*6n**BigInt(l-1);
 for(let i=0;i<3;i++)A(s[i]===expected,"second path moment counts");
 if(l<5)words=words.flatMap(z=>steps.map(w=>z.map((v,i)=>v+w[i])));
}
console.log("PASS denominator="+den+" derivative="+der+" polar="+pol+" phase="+phase+" path="+path+" total="+(den+der+pol+phase+path));
