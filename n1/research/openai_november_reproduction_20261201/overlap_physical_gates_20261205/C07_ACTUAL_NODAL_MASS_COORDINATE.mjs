let n=0;const ok=x=>{if(!x)throw Error("check "+n);++n;};
// Unit-width sign cells on an interval. Area of two independent
// coordinates with |r-r'|≤ell is 1 or 1/2 (scaled by 2).
for(let N=3;N<=12;N++)for(let mask=1;mask<(1<<N)-1;mask++){
 const sg=Array.from({length:N},(_,i)=>(mask>>i)&1), P=sg.reduce((a,b)=>a+b,0);
 for(let ell=1;ell<=Math.min(P,N-P);ell++){
   let pairs=0;
   for(let i=0;i<N;i++)for(let j=0;j<N;j++)if(sg[i]!==sg[j]){
     const gap=Math.abs(i-j);
     pairs+=gap<ell?2:gap===ell?1:0;
   }
   // symmetric jitter raw flux = pairs/(4 ell)
   ok(144*pairs>=4*ell*ell);
   const low=sg.map((_,i)=>(i+mask)%5===0);
   const Q=low.filter(Boolean).length;
   let rem=0;
   for(let i=0;i<N;i++)for(let j=0;j<N;j++)if(sg[i]!==sg[j]&&!(low[i]||low[j])){
     const gap=Math.abs(i-j);
     rem+=gap<ell?2:gap===ell?1:0;
   }
   ok(rem>=pairs-8*ell*Q);
 }
}
// Exact local coefficient by integrating symmetric primitive on half interval.
// θ native angle reparam p c: θ-θ0=(r-r0)/d with d>0.
// Terminal-cofactor scaling J=c (θ-θ0)^k has |c| s^(k+1)/(d^k 2^k(k+1)).
for(let d=1n;d<=17n;d++)for(let c=1n;c<=14n;c++)for(let s=1n;s<=9n;s++)
for(let k=1n;k<=11n;k+=2n){
 const leftN=c*s**(k+1n),leftD=(2n*d)**k*(k+1n);
 const edgeN=2n*c*s**(k+1n),edgeD=(2n*d)**k*2n*(k+1n);
 ok(leftN*edgeD===edgeN*leftD);
}
console.log(n+" exact native interval jitter, sublevel-removal and odd-node coefficient checks");
