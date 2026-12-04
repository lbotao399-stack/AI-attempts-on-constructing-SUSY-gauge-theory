// Exact checks of the one-component Wilson AP inverse and killed-path support.
const prime=1009n, mod=x=>(x%prime+prime)%prime;
function pow(x,n){let z=1n;for(;n;n>>=1n,x=mod(x*x))if(n&1n)z=mod(z*x);return z;}
const inv=x=>pow(mod(x),prime-2n);
let inverse=0, support=0;
for(let N=6;N<=80;N++)for(let u=1n;u<=8n;u++){
 const c=mod(1n+u*inv(BigInt(N)));
 if(c===0n)continue;
 const e=pow(inv(c),BigInt(N));if(mod(1n+e)===0n)continue;
 const g=Array.from({length:N},(_,n)=>mod(pow(inv(c),BigInt(n+1))*inv(1n+e)));
 for(let n=0;n<N;n++){
   const pred=n===0?-g[N-1]:g[n-1];
   if(mod(c*g[n]-pred)!==BigInt(n===0))throw Error("AP inverse");
   inverse++;
 }
}
for(let N=12;N<=40;N+=2){
 const L=Math.floor(N/4);
 const labels=[1,L+2], start=labels.map(a=>a+Math.floor(L/2));
 for(let k=0;k<2;k++){
   const a=labels[k],b=a+L;
   let w=Array(N).fill(0n);w[start[k]]=1n;
   for(let s=0;s<=N;s++){
     if(w.some((x,j)=>(j<a||j>=b)&&x!==0n))throw Error("escaped slab");
     if(w.reduce((a,b)=>a+b,0n)>4n**BigInt(s))throw Error("not substochastic");
     support++;
     w=w.map((x,j)=>(j<a||j>=b)?0n:2n*x+(w[j-1]||0n)+(w[j+1]||0n));
   }
 }
}
console.log({inverse,support});
let fchecks=0;
for(let N=4;N<=43;N++){
 const mod=x=>(x%(N*N)+N*N)%(N*N);
 const u1=(i,j)=>-j, u2=(i,j)=>j===N-1?N*i:0;
 for(let i=0;i<N;i++)for(let j=0;j<N;j++){
  if(mod(u1(i,j)+u2((i+1)%N,j)-u1(i,(j+1)%N)-u2(i,j))!==1)throw Error("uniform periodic flux");
  fchecks++;
 }
}
console.log({fchecks});
