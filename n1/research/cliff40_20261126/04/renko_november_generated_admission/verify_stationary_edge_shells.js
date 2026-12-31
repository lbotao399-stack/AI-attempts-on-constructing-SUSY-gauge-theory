'use strict';
// Exact finite rectangular-torus shell counts. No sampling of the physical law.
let balls=0,shells=0,saturated=0;
function check(x){if(!x)throw Error('failed');}
function prod(a){return a.reduce((x,y)=>x*y,1);}
for(let a=1;a<=7;a++)for(let b=1;b<=7;b++)for(let c=1;c<=7;c++)for(let d=1;d<=7;d++){
 const periods=[a,b,c,d];
 for(let l=1;l<=7;l++){
  const sides=periods.map(n=>Math.min(n,l)),v=prod(sides);
  if(sides.every((s,i)=>s===periods[i]))saturated++;
  // Exact product of per-coordinate translate counts (multiset labels).
  let prev=v;
  for(let k=0;k<=7;k++){
   const factors=periods.map((n,i)=>Math.min(n,sides[i]+2*k));
   const N=prod(factors);
   check(N*l**4<=v*(l+2*k)**4);balls++;
   if(k>0){check((N-prev)*l**4<=8*v*(l+2*k)**3);shells++;}
   prev=N;
  }
 }
}
console.log(JSON.stringify({balls,shells,saturated,status:'PASS'}));
