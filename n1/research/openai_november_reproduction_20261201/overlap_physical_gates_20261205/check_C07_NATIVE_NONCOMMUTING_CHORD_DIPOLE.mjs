// Integer homogeneous quaternion replay, with exact Haar degree-two spherical moment.
const U=[[0n,1n,0n,0n],[0n,0n,1n,0n],[0n,0n,0n,1n]], conj=x=>x.map((v,i)=>i?-v:v);
const mul=(a,b)=>[a[0]*b[0]-a[1]*b[1]-a[2]*b[2]-a[3]*b[3],a[0]*b[1]+a[1]*b[0]+a[2]*b[3]-a[3]*b[2],a[0]*b[2]-a[1]*b[3]+a[2]*b[0]+a[3]*b[1],a[0]*b[3]+a[1]*b[2]-a[2]*b[1]+a[3]*b[0]];
const f=(a,b)=>a.map((x,i)=>x-b[i]), sc=(v,d)=>v.map(x=>x*d), cp=(g,q)=>mul(mul(g,q),conj(g)), check=(a,b)=>a.forEach((v,i)=>ck(v===b[i]));
const q=(scalar,vec)=>vec.map((v,i)=>i?v:scalar), dot=(a,b)=>a.slice(1).reduce((z,x,i)=>z+x*b[i+1],0n);
let ct=0;const ck=v=>{if(!v)throw Error("replay "+ct);ct++;};
for(const a of U)for(const b of U)if(a!==b)for(let j=-8;j<=8;j++)for(let k=-8;k<=8;k++)for(let l=-3;l<=3;l++){
 const ti=BigInt(j),si=BigInt(k), h=BigInt(l);const c=mul(a,b), t=2n*ti,s=2n*si,r=1n+h*h,x=3n+h*h;
 const A=(sg=1n)=>q(1n-ti*ti,sc(a,sg*t));
 const B=(sg=1n)=>q(1n-si*si,sc(b,sg*s));
 const comm=(t=1n,s=1n)=>f(mul(A(t),B(s)),mul(B(s),A(t)));
 ck(dot(a,b)===0n);check(comm(),sc(c,2n*t*s));
 check(cp(a,A()),A());check(cp(a,B()),B(-1n));check(cp(b,A()),A(-1n));check(cp(b,B()),B());
 for(const xi of [a,b,c])for(const sign of [-1n,1n]){
   const v=sc(xi,sign),Q=q(x,sc(v,r)), F=(A0,B0,z)=>mul(z,comm(A0,B0))[0];
   ck(F(1n,1n,Q)===-2n*r*t*s*dot(v,c));
   ck(4n*F(1n,1n,Q)===F(1n,1n,Q)-F(-1n,1n,Q)-F(1n,-1n,Q)+F(-1n,-1n,Q));
   ck(F(1n,1n,Q)===F(1n,-1n,cp(a,Q)));ck(F(1n,1n,Q)===F(-1n,1n,cp(b,Q)));
 }
 // Octahedral spherical cubature is exact for the degree-two dipole moment.
 const dip=[0n,0n,0n,0n];for(const xi of [a,b,c])for(const sign of [-1n,1n]){
   const v=sc(xi,sign),Q=q(x,sc(v,r));for(let i=1;i<4;i++)dip[i]+=v[i]*mul(Q,comm())[0];
 }
 check(dip,sc(c,-4n*r*t*s)); // divide by the six equally weighted nodes
 // Even derivative Taylor bound tests on an exact odd/odd signed polynomial.
 const K=h*h+1n,p=h*h-2n,q0=h*h-3n,w=h; const poly=t*s*(K+p*t*t+q0*s*s+w*t*t*s*s);
 const abs=z=>z>=0n?z:-z, Mt=6n*(abs(p)+3n*abs(w)*s*s), Ms=6n*(abs(q0)+3n*abs(w)*t*t);
 ck(6n*abs(poly-t*s*K)<=abs(t*s)*(Mt*t*t+Ms*s*s));
}
console.log(ct+" exact quaternion parity, angular moment, and Taylor checks");
