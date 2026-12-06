import assert from "node:assert/strict";
const qm=([a,b,c,d],[e,f,g,h])=>[a*e-b*f-c*g-d*h,a*f+b*e+c*h-d*g,a*g-b*h+c*e+d*f,a*h+b*g-c*f+d*e];
const qc=([a,b,c,d])=>[a,-b,-c,-d], abs=x=>x<0n?-x:x, min=(x,y)=>x<y?x:y;
const A=[3n,4n,0n,0n],g=[999999n,2000n,0n,0n],h=[0n,0n,1n,0n],U=qm(A,g),Up=qm(A,qm(qm(h,g),qc(h)));
assert.deepEqual(qm(qm(h,g),qc(h)),[999999n,-2000n,0n,0n]);
assert.equal(qm(qc(A),U)[0],24999975n);
assert.equal(qm(qc(A),Up)[0],24999975n);
let k=3;
for(let a=1n;a<=11n;a++)for(let b=1n;b<=9n;b++)for(let c=1n;c<=13n;c++)for(let d=1n;d<=10n;d++){
 const C=[a,d,b,c],N=[b,-c,d,-a],step=[[0,1,2,3],[0,1,2,3],[0,1,2,3],[0,1,2,3]];
 let z=0n, I=0n,L=0n,X=0n,def=0n,tl=0n;
 for(let i=0;i<4;i++) {
  I+=C[i]*N[i];z+=C[i]*abs(N[i]);
  for(const j of step[i]){
   const u=abs(N[i]),v=abs(N[j]),m=min(C[i]*u,C[j]*v);
   L+=C[i]*u-m;if(N[i]*N[j]<0n)X+=m;
   const defect=abs(C[j]-C[i])*(C[j]>=C[i]?v:u);
   assert(abs(C[j]*v-C[i]*u)<=min(C[i],C[j])*abs(N[j]-N[i])+defect); k++;
   def+=abs(C[j]*v-C[i]*u);
   tl+=(N[j]<0n?-1n:1n)*m;
  }
 }
 assert.equal(2n*L,def);k++;
 assert(abs(4n*I-tl)<=L);k++;
 assert(2n*X<=4n*z);k++;
 const K=step.map((row,i)=>row.map((j)=>min(C[i],C[j])));
 for(let i=0;i<4;i++)for(let j=0;j<4;j++){assert.equal(K[i][j],K[j][i]);k++;}
}
console.log(k+" exact quaternion and actual-minimum normalization assertions");
