"use strict";
const assert = require("node:assert/strict");
let checks = 0;
for (let n=2;n<=5;n++) for(let trial=0;trial<9;trial++){
 const es=[]; for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)es.push([a,b,BigInt(1+(a*7+b*5+trial)%4)]);
 const den=7n, E=es.length, Z=Array(1<<n).fill(0n), cycles=[];
 for(let mask=0;mask<(1<<E);mask++){
  let t=0,prod=1n,k=0;const d=Array(n).fill(0),reach=[0];
  for(let i=0;i<E;i++)if(mask>>i&1){const[a,b,w]=es[i];t^=(1<<a)|(1<<b);d[a]++;d[b]++;prod*=w;k++;}
  Z[t]+=prod*den**BigInt(E-k);
  if(k>=3&&d.every(x=>x===0||x===2)){
   reach[0]=d.findIndex(x=>x>0);const vis=new Set(reach);
   for(const a of reach)for(let i=0;i<E;i++)if(mask>>i&1){const [u,v]=es[i];const b=u===a?v:v===a?u:-1;if(b>=0&&!vis.has(b)){vis.add(b);reach.push(b);}}
   if(vis.size===k)cycles.push([prod,den**BigInt(k)]);
  }
 }
 let un=1n,ud=1n;for(const[p,q]of cycles){un*=p+q;ud*=q;}
 assert(Z[0]*ud<=un*den**BigInt(E));checks++;
 for(let a=0;a<n;a++)for(let b=a+1;b<n;b++){
  let P=0n;
  function paths(u,seen,w,k){if(u===b){P+=w*den**BigInt(n-1-k);return;}
   for(const[i,j,x]of es){const v=i===u?j:j===u?i:-1;if(v>=0&&!(seen>>v&1))paths(v,seen|(1<<v),w*x,k+1);}}
  paths(a,1<<a,1n,0);
  assert(Z[(1<<a)|(1<<b)]*den**BigInt(n-1)<=P*Z[0]);checks++;
 }
}
for(let a=0;a<=4;a++)for(let b=0;b<=4;b++)for(let c=0;c<=4;c++){
 const C=1+a*b+a*c+b*c,S=a+b+c+a*b*c;
 assert(S<=C*(a+b+c));checks++;
}
console.log(checks+" exact checks");
