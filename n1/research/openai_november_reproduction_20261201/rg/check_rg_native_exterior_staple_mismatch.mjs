const abs=x=>x<0n?-x:x;
function gcd(x,y){x=abs(x);y=abs(y);while(y)[x,y]=[y,x%y];return x||1n;}
function R(x,y=1){x=BigInt(x);y=BigInt(y);if(y<0n){x=-x;y=-y;}const g=gcd(x,y);return [x/g,y/g];}
const a=([x,y],[u,v])=>R(x*v+u*y,y*v),m=([x,y],[u,v])=>R(x*u,y*v),neg=([x,y])=>[-x,y],s=(u,v)=>a(u,neg(v)),d=([x,y],[u,v])=>R(x*v,y*u),cmp=([x,y],[u,v])=>x*v-u*y,z=R(0),o=R(1),two=R(2),sq=x=>m(x,x);
const plus=(u,v)=>u.map((x,k)=>a(x,v[k])),minus=(u,v)=>u.map((x,k)=>s(x,v[k])),inner=(u,v)=>u.reduce((x,y,k)=>a(x,m(y,v[k])),z);
const qnorm=u=>inner(u,u), q0=[o,z,z,z],qz=[z,z,z,z];
function stereo(x,y,z0,b){const k=x*x+y*y+z0*z0,h=b*b+k;return [R(b*b-k,h),R(2*b*x,h),R(2*b*y,h),R(2*b*z0,h)];}
let N=0,seed=92837;
const rng=()=>((seed=(Math.imul(seed,1664525)+1013904223)>>>0)>>>12)%17-8;
const ck=(x,msg)=>{if(!x)throw Error(msg);N++;};
for(let t=0;t<1536;t++){
 const v=Array.from({length:6},()=>stereo(rng(),rng(),rng(),1+Math.abs(rng())));
 const sum=v.reduce(plus,qz), A=s(R(6),sum[0]), FS=qnorm([z,...sum.slice(1)]);
 let D=z;for(let i=0;i<6;i++)for(let j=i+1;j<6;j++){const u=qnorm(minus(v[i],v[j]));ck(cmp(u,m(two,s(o,inner(v[i],v[j]))))===0n,'Wilson loop');D=a(D,u);}
 ck(cmp(D,s(R(36),qnorm(sum)))===0n,'D variance');
 ck(cmp(D,s(s(m(R(12),A),sq(A)),FS))===0n,'force and energy');
 ck(cmp(D,m(R(12),A))<=0n,'D moments');
}
for(let t=0;t<=1200;t++){
 const x=R(t,1200), xr=s(o,x);let B=R(1,2), X=x,P=z;
 for(let j=1;j<=12;j++){
   P=a(P,m(B,X)); X=m(X,x);const A=s(o,P),upper=s(A,X);
   ck(cmp(A,z)>=0n&&cmp(sq(A),xr)>=0n,'positive Taylor terms');
   ck(cmp(upper,z)<=0n||cmp(sq(upper),xr)<=0n,'positive tail enclosure');
   B=m(B,R(2*j-1,2*(j+1)));
 }
}
for(let k=1;k<=512;k++){
 const q=stereo(k,0,0,513),qdag=[q[0],neg(q[1]),z,z],v=[q,qdag,q0,q0,q0,q0],sum=v.reduce(plus,qz);
 const r=sum[0],A=s(R(6),sum[0]),F=qnorm([z,...sum.slice(1)]);
 ck(cmp(F,z)===0n&&cmp(A,s(R(6),r))===0n&&cmp(A,m(two,s(o,q[0])))===0n,'Cartan no-go');
}
console.log(N+' exact Wilson pair, positive remainder, and Cartan no-go checks passed');
