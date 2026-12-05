// Exact paired-product and four-dimensional shell replay.
function ok(q,s){if(!q)throw Error(s);}
const prod=a=>a.reduce((p,q)=>p*BigInt(q),1n);let kTest=0,sTest=0;
for(const h of [1,2,3])for(const a of [1,3,5])for(let k=1;k<=5;k++)for(let r=0;r<=k;r++){
 const m=h+a;
 const visit=(arr,i)=>{
   if(i<k){const z=i<r?m:h;for(const v of new Set([0,1,z-1,z]))if(v>=0)visit(arr.concat([v]),i+1);return;}
   arr.sort((a,b)=>b-a);const j=Math.max(0,k-r-1);
   ok(prod(arr.slice(0,-1))<=BigInt(m)**BigInt(k-1-j)*BigInt(h)**BigInt(j),"remove one Kramers pair");
   ok(prod(arr)<=BigInt(m)**BigInt(r)*BigInt(h)**BigInt(k-r),"ordinary rank");
   for(let s=0;s<=k;s++){
     const z=arr.map((v,i)=>i>=k-s?Math.min(1,v):v);
     ok(prod(z)<=BigInt(m)**BigInt(k-s),"compact null capture product");
     ok(prod(z.slice(0,-1))<=BigInt(m)**BigInt(k-1-Math.max(0,s-1)),"compact null deflation");
   }kTest++;
 };visit([],0);
}
for(let N=2;N<=15;N++){
 const shell=Array(2*N+1).fill(0);
 for(let i=0;i<N;i++)for(let j=0;j<N;j++)for(let k=0;k<N;k++)for(let l=0;l<N;l++){
  const d=[i,j,k,l].reduce((s,t)=>s+Math.min(t,N-t),0);shell[d]++;
 }
 for(let t=0;t<shell.length;t++){ok(shell[t]<=16*(t+1)**3,"four-dimensional cubic shell");sTest++;}
}
console.log("exact paired-pressure/capture and cubic shell fixtures",kTest,sTest);
