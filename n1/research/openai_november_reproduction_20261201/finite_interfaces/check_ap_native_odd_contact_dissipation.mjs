// Exact replay of native transfer contact/commutator algebra in diagonal fixtures.
let seed=181,checks=0;
const rng=n=> (seed=(48271*seed)%2147483647)%n;
const pow=(x,n)=>x**BigInt(n);
for(let a=0;a<384;a++){
 const n=6,N=6+3*rng(9),t=1+Math.floor(N/3);
 const lam=Array.from({length:n},()=>1n+BigInt(rng(10)));
 const O=Array.from({length:n},()=>Array(n).fill(0n));
 for(let i=0;i<n;i++)for(let j=0;j<i;j++)if((i+j)%2) O[i][j]=O[j][i]=BigInt(rng(17)-8);
 const C=Array(N+1).fill(0n);
 let comm=0n;
 for(let i=0;i<n;i++)for(let j=0;j<n;j++){
   const v=O[i][j]**2n,p=lam[i],q=lam[j];
   for(let s=0;s<=N;s++) C[s]+=v*pow(p,s)*pow(q,N-s);
   for(let s=0;s<N-1;s++)comm+=v*(p-q)**2n*pow(p,s)*pow(q,N-2-s);
 }
 if(2n*(C[0]-C[1])!==comm)throw Error('exact two-clock commutator');
 for(let s=1;s<N;s++){
   if(C[s]!==C[N-s] || C[s]**2n>C[s-1]*C[s+1])throw Error('symmetric log-convex trace');
   checks++;
 }
 if(C[t]*pow(C[0],t-1)<pow(C[1],t))throw Error('macroscopic tangent test');
 checks+=2;
}
console.log({checks});

// Exact arithmetic for rank-three clover gradient trace in rotated Cayley fixtures.
{
 const p=1009n,mod=x=>(x%p+p)%p;
 const pw=(a,n)=>{let r=1n; for(a=mod(a);n;n>>=1n,a=mod(a*a)) if(n&1n)r=mod(r*a); return r;};
 const dot=(a,b)=>mod(a.reduce((s,x,i)=>s+x*b[i],0n));
 const qmul=([a,b,c,d],[x,y,z,w])=>[a*x-b*y-c*z-d*w,a*y+b*x+c*w-d*z,a*z-b*w+c*x+d*y,a*w+b*z-c*y+d*x].map(mod);
 const cay=(a,b,c)=>{const r=mod(a*a+b*b+c*c),t=mod(1n+r);return t?[1n-r,2n*a,2n*b,2n*c].map(v=>mod(v*pw(t,p-2n))):null};
 const e=Array.from({length:4},(_,j)=>Array.from({length:4},(_,i)=>BigInt(i===j)));
 let gradients=0;
 for(let i=0;i<512;i++){
   const ran=()=>BigInt(rng(1009)),q=cay(ran(),ran(),ran()),l=cay(ran(),ran(),ran()),r=cay(ran(),ran(),ran());
   if(!q||!l||!r)continue;
   const rot=x=>qmul(qmul(l,x),r),Rq=rot(q);
   let trace=0n;
   for(let j=1;j<4;j++){
     const row=e.map(v=>rot(v)[j]),z=dot(row,q);
     const grad=row.map((v,k)=>mod(v-z*q[k]));
     trace=mod(trace+dot(grad,grad));
   }
   if(trace!==mod(3n-dot(Rq.slice(1),Rq.slice(1))))throw Error('rank-three clover sphere gradient');
   gradients++;
 }
 console.log({gradients});
}
