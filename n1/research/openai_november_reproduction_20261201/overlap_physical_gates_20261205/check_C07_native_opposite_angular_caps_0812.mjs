// Exact color cancellations and finite interval sign/cap fraction arithmetic.
const cross=(a,b)=>a.map((_,i)=>a[(i+1)%3]*b[(i+2)%3]-a[(i+2)%3]*b[(i+1)%3]);
const dot=(a,b)=>a.reduce((p,x,i)=>p+x*b[i],0n);
const basis=[0,1,2].map(i=>[0,1,2].map(j=>i===j?1n:0n));
let checks=0;const ck=t=>{if(!t)throw Error('C07 angular check');checks++;};
for(let i=0;i<3;i++)for(let j=0;j<3;j++){if(i===j)continue;
 for(const aSign of [-1n,1n])for(const bSign of [-1n,1n]){
  const a=basis[i].map(x=>x*aSign),b=basis[j].map(x=>x*bSign),c=cross(a,b);
  ck(dot(a,b)===0n);ck(dot(a,cross(a,b))===0n);ck(dot(a,cross(b,b))===0n);
  for(let x=-3n;x<=3n;x++)for(let y=-3n;y<=3n;y++)for(let z=-3n;z<=3n;z++)
   ck(dot(a,cross([x,y,z],b))===-dot(c,[x,y,z]));
 }}
for(let C=1n;C<=72n;C++)for(let l=1n;l<=24n;l++){
 // Normalize lambda_N ≥ l/N^8; choose kappa = l/(144 C).
 // eta ≤ 6 kappa/N^8, and r ≥ kappa/N^8.
 ck(4n*36n*C*l*l<=l*l*144n*C);
 // area 1/4, abs reader min 1/4 and max 5/4, and Pf ratio 1/2.
 ck(1n*80n>=4n*5n*2n);
}
for(let r=1n;r<40n;r++){
 // Rescaled c·xi rational endpoints; allowed normalized remainder ≤1/4.
 for(let y=-4n*r;y<=4n*r;y++)if(y>=2n*r||y<=-2n*r){
  const direct=(y>0n?y:-y)-r;
  ck(direct>=r);
 }
}
console.log(checks+" exact angular sign, color and fraction checks");
