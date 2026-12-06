const p=1009,md=x=>(x%p+p)%p;
const inv=x=>{let a=md(x),z=1;if(!a)throw Error("inverse");for(let k=p-2;k;k>>=1,a=md(a*a))if(k&1)z=md(z*a);return z;};
const Q=(x,y,z)=>{let t=md(x*x+y*y+z*z),a=inv(1+t);return [1-t,2*x,2*y,2*z].map(q=>md(q*a));};
const I=[1,0,0,0],e=Array.from({length:4},(_,i)=>I.map((_,j)=>+(i===j)));
const C=a=>[a[0],...a.slice(1).map(x=>md(-x))];
const M=([a,b,c,d],[e,f,g,h])=>[a*e-b*f-c*g-d*h,a*f+b*e+c*h-d*g,a*g-b*h+c*e+d*f,a*h+b*g-c*f+d*e].map(md);
const F=(A,L,B,R)=>M(M(M(A,L),B),C(R))[0];
const eq=(A,B)=>A.every((x,i)=>x===B[i]);
let count=0;const ok=x=>{if(!x)throw Error("exact fixture "+count);++count;};
for(let x=1;x<=31;x++)for(let y=1;y<=21;y++){
 let A,B,R,S;
 try{A=Q(x,y,x+y);B=Q(y,y+1,x+3);R=Q(y,1,x);S=Q(x,2,y);}catch{continue;}
 for(const [r,s] of [[R,S],[I,I],[C(M([-1,0,0,0],I)),[p-1,0,0,0]]]){
   const AP=M(A,r),BP=M(s,B);
   let D=0,ident=true;
   for(const L of e)for(const Z of e){
      const d=md(F(AP,L,BP,Z)-F(A,L,B,Z));D=md(D+d*d);if(d)ident=false;
   }
   ok(md(D*inv(16))===md((1-r[0]*s[0])*inv(2)));
   const central=r.slice(1).every(x=>x===0)&&s.slice(1).every(x=>x===0)&&r[0]===s[0];
   ok(ident===central);
 }
 const h=Q(x%7,0,0),TA=[0,1,0,0],TB=[0,0,1,0];
 const Ha=[h[0],h[1],0,0],Hb=[h[0],0,h[1],0];
 const Z=M(M(M(C(A),C(Ha)),A),Hb),a=M(M(C(A),TA),A);
 const d=md(a.reduce((s,x,i)=>s+md(x-TB[i])**2,0));
 ok(Z[0]===md(1-h[1]**2*d*inv(2)));
}
for(const N of [3,4,5,6,7,8]){
 const edge=new Set(),v=(x)=>x.join(',');
 for(let a=0;a<N;a++)for(let b=0;b<N;b++)for(let c=0;c<N;c++)for(let t=0;t<N;t++)for(let k=0;k<3;k++){
  const x=[a,b,c,t],y=x.map((u,i)=>i===k?(u+1)%N:u),id=[v(x),v(y)].sort().join('|');
  ok(!edge.has(id));edge.add(id);
 }
}
console.log(count+" exact mixed-pair uniqueness, quaternion intertwiner, and Haar-variance checks");
