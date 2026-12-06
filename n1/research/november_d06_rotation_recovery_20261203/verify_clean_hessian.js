"use strict";
const ck=(b,m)=>{if(!b)throw Error(m)};
const qmul=(a,b)=>[
 a[0]*b[0]-a[1]*b[1]-a[2]*b[2]-a[3]*b[3],
 a[0]*b[1]+a[1]*b[0]+a[2]*b[3]-a[3]*b[2],
 a[0]*b[2]-a[1]*b[3]+a[2]*b[0]+a[3]*b[1],
 a[0]*b[3]+a[1]*b[2]-a[2]*b[1]+a[3]*b[0]];
const qc=q=>[q[0],-q[1],-q[2],-q[3]];
const dot=(a,b)=>a.reduce((s,x,i)=>s+x*b[i],0n);
let axes=0,loops=0,inc=0,der=0;
for(let s of [-1n,1n])for(let t of [-1n,1n]){
 const a=[3n,4n*s,0n,0n],b=[3n,0n,4n*t,0n];
 const l=qmul(qmul(qmul(a,b),qc(a)),qc(b));
 const w=qmul(qmul(a,l),qc(a));
 const v=l.slice(1).map(x=>25n*x),u=w.slice(1),D=15625n**2n;
 ck(dot(l.slice(1),l.slice(1))===377856n,"commutator axis norm");
 ck(dot(v,u)===82944n*625n,"conjugated axis dot");
 ck(dot(v,v)===dot(u,u),"conjugation norm");
 const K=v.map((x,i)=>v.map((y,j)=>4n*((i===j?2n*dot(v,v):0n)-x*y-u[i]*u[j])-(i===j?3n*D:0n)));
 const det=K[0][0]*(K[1][1]*K[2][2]-K[1][2]*K[2][1])-K[0][1]*(K[1][0]*K[2][2]-K[1][2]*K[2][0])+K[0][2]*(K[1][0]*K[2][1]-K[1][1]*K[2][0]);
 ck(K[0][0]>0n&&K[0][0]*K[1][1]-K[0][1]*K[1][0]>0n&&det>0n,"exact joint gap >3");
 axes++;
}
for(let M=1;M<=5;M++)for(let extra=0;extra<=2;extra++){
 let L=4*M+1+extra,census=new Map();
 for(let x=0;x<L;x++)for(let y=0;y<L;y++){
  let s=x<=L-1-x?1:-1,t=y<=L-1-y?1:-1;
  const A=[s,0],B=[0,t],Ai=[-s,0],Bi=[0,-t];
  const word=vs=>vs.flatMap(v=>Array.from({length:M},()=>v));
  const words=[word([A,B,Ai,Bi]),word([A,A,B,Ai,Bi,Ai])];
  for(const steps of words){
   let u=x,v=y;
   for(const [du,dv] of steps){let q=u+du,r=v+dv;ck(q>=0&&q<L&&r>=0&&r<L,"complete inward rectangle");
    let key=du?[Math.min(q,u),v,0].join(","):[u,Math.min(r,v),1].join(",");
    census.set(key,(census.get(key)||0)+1);u=q;v=r;}
   ck(u===x&&v===y,"closed based loop");loops++;
  }
 }
 for(const z of census.values())ck(z<=40*M,"translated step incidence");inc+=census.size;
}
for(const [c,s,n] of [[3n,4n,5n],[5n,12n,13n],[8n,15n,17n],[1n,0n,1n],[0n,1n,1n]])
for(let f=-8n;f<=8n;f++){
 ck(c*c+s*s===n*n,"unit angle");
 const p2=8n*s*s*(c*c-s*s)*f*f-16n*s*s*c*c*f*f;
 ck(p2===-8n*s*s*n*n*f*f,"Wilson opposite-amplitude Hessian");der++;
}
console.log("PASS axes="+axes+" loops="+loops+" incidence="+inc+" Hessian="+der+" total="+(axes+loops+inc+der));
