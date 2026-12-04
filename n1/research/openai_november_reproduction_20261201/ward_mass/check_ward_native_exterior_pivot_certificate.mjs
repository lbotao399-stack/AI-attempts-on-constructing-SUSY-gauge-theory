import assert from 'node:assert/strict';
const abs=x=>x<0n?-x:x;
const M=[...Array(61)].map((_,i)=>[0,1,2,3].map(j=>BigInt((i*i*3+13*j+19*i*j+j*j*11)%101-50)));
const vals=[-3n,-2n,-1n,0n,1n,2n,3n];
const T=([a,b,c,d],u,v)=>[a,b-v*a,c-u*a,d-u*b-v*c+u*v*a];
const D=([a,b,c,d])=>a*d-b*c;
const H=([a,b,c,d],[e,f,g,h])=>a*h+e*d-b*g-f*c;
const U=(xs)=>xs.map(([a,b,c,d])=>[a,b,c,d,a*d-b*c]).reduce((m,x)=>m.map((v,i)=>v+x[i]),[0n,0n,0n,0n,0n]);
let count=0;
for(const u of vals)for(const v of vals)for(let i=0;i<M.length;i++){
 const x=M[i], y=M[(13*i+7)%M.length], z=M[(7*i+1)%M.length];
 assert.equal(D(x),D(T(x,u,v)));count++;
 assert.equal(H(x,y),H(T(x,u,v),T(y,u,v)));count++;
 const xs=[x,y,z], tx=xs.map(q=>T(q,u,v)), S=U(xs), TT=U(tx);
 assert.equal(D(S)-S[4],D(TT)-TT[4]);count++;
}
const errs=[-5n,-3n,0n,2n,4n], support=errs.map(abs), variation=([a,b,c,d],[e,f,g,h])=>abs(a)*h+abs(d)*e+e*h+abs(b)*g+abs(c)*f+f*g;
for(const x of M)for(let a=0;a<5;a++)for(let b=0;b<5;b++)for(let c=0;c<5;c++)for(let d=0;d<5;d++){
 const uv=[a,b,c,d];assert(abs(D(x.map((v,i)=>v+errs[uv[i]]))-D(x))<=variation(x,uv.map(i=>support[i])));count++;
}
// Common integer scaling of an exact finite-rational law.
for(let m=1;m<=12;m++)for(let f=0;f<M.length;f++){
 const x=Array.from({length:m},(_,i)=>M[(f+11*i)%M.length][i%4]), w=x.map((_,i)=>BigInt((f+5*i)%13+1));
 const z=w.reduce((s,v)=>s+v,0n), s0=x.reduce((s,v,i)=>s+w[i]*v,0n),s1=x.reduce((s,v,i)=>s+w[i]*v**2n,0n);
 const p=x.reduce((a,u,i)=>a+x.reduce((b,v,j)=>b+w[i]*w[j]*(u-v)**2n,0n),0n);
 assert.equal(p,2n*(s1*z-s0*s0));count++;
 const L=x.reduce((s,v)=>v>s?v:s)-x.reduce((s,v)=>v<s?v:s);
 assert(4n*(s1*z-s0*s0)<=L*L*z*z);count++;
}
for(let k=2n;k<=20n;k++){
 const V=[-1n,1n];
 // h=1/k; units k^-2.
 const X=V.flatMap(b=>V.flatMap(c=>V.map(q=>[k*k,k*k+k*b,k*k+k*c,k*k+k*(b+c)+q])));
 const Y=X.map(v=>T(v,1n,1n));
 const widths=x=>[0,1,2,3].map(j=>x.reduce((s,v)=>v[j]>s?v[j]:s,x[0][j])-x.reduce((s,v)=>v[j]<s?v[j]:s,x[0][j]));
 assert.deepEqual(widths(X),[0n,2n*k,2n*k,4n*k+2n]);count++;
 assert.deepEqual(widths(Y),[0n,2n*k,2n*k,2n]);count++;
}
console.log({exactChecks:count});
