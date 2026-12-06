const n=6, W=[0,1,2,3,4,5],sg=[1,1,1,-1,-1,-1];
const bits=m=>W.map(i=>(m>>i)&1);
let checks=0;
function ck(x){if(!x)throw Error(checks);checks++;}
for(let seed=0;seed<160;seed++){
 const J=W.filter(i=>(seed+3*i)%7<4),N=Array(n).fill(0n),IX=Array(n).fill(0n), cov=Array.from({length:n},()=>Array(n).fill(0n)); 
 let Z=0n,Qi=0n,Q2=0n,Br=0n;const tail=Array(n+1).fill(0n), hist=[]; 
 for(let h=0;h<9;h++){
  let Wh=0n; const q=(seed+2*h)%7-3;
  for(let m=0;m<1<<n;m++){
   const B=bits(m);if(B.reduce((z,v,j)=>z+v*sg[j],0)!==q)continue;
   // Common denominators are cleared in these synthetic positive coefficients.
   let w=BigInt(1+(seed*(m+1)+h*(7+m)+3*m*m)%229);
   if((m+h+seed)%7===0)w=0n;
   const count=J.reduce((z,i)=>z+B[i],0);
   Z+=w;Wh+=w;Qi+=w*BigInt(q);Q2+=w*BigInt(q*q);
   Br+=w*2n**BigInt(count);
   for(let x=0;x<=count;x++)tail[x]+=w;
   for(let i=0;i<n;i++)if(B[i]){
    N[i]+=w;IX[i]+=w*BigInt(q);
    for(let j=0;j<n;j++)if(B[j])cov[i][j]+=w;
   }
  }
  hist.push([Wh,q]);
 }
 ck(Qi===hist.reduce((z,[w,q])=>z+w*BigInt(q),0n));
 ck(Q2===cov.reduce((z,r,i)=>z+r.reduce((y,v,j)=>y+BigInt(sg[i]*sg[j])*v,0n),0n));
 for(let i=0;i<n;i++){
  ck(IX[i]*Z-N[i]*Qi===cov[i].reduce((z,v,j)=>z+BigInt(sg[j])*(v*Z-N[i]*N[j]),0n));
  ck(IX[i]===cov[i].reduce((z,v,j)=>z+BigInt(sg[j])*v,0n));
 }
 for(let x=0;x<=n;x++)ck(tail[x]*2n**BigInt(x)<=Br);
}
console.log(checks);
