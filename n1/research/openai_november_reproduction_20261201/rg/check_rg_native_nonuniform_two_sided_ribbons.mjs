// Exact quaternion word audit for two-sided periodic ribbon envelopes.
const e=[1,0,0,0],mul=([a,b,c,d],[r,s,t,u])=>[a*r-b*s-c*t-d*u,a*s+b*r+c*u-d*t,a*t-b*u+c*r+d*s,a*u+b*t-c*s+d*r],inv=([a,b,c,d])=>[a,-b,-c,-d],pow=(x,k)=>{let y=e;if(k<0){x=inv(x);k=-k}for(;k;k--)y=mul(y,x);return y};
const N=5,P=[...Array(N**4).keys()].map(n=>[0,1,2,3].map(i=>Math.floor(n/N**i)%N)),key=x=>x.reduce((z,y,i)=>z+y*N**i,0),at=(x,j,s)=>x.map((a,i)=>i===j?s:a),sh=(x,j)=>at(x,j,(x[j]+1)%N);let checks=0,seed=57;
const rnd=()=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed>>>24},g=()=>{const r=rnd();return e.map((_,i)=>i===((r>>1)%4)?(r%2?-1:1):0)};
const eq=(x,y)=>{checks++;if(x.some((t,i)=>t!==y[i]))throw Error(JSON.stringify([x,y]));};
for(let fixture=0;fixture<4;fixture++){
const U=P.map(()=>[g(),g(),g(),g()]);let V=U;
for(let i=0;i<4;i++){
 const G=P.map(()=>e);
 for(const x of P.filter(x=>x.slice(0,i+1).every(t=>!t))){
 const path=x=>{const p=[e];for(let s=0;s<N;s++)p.push(mul(p.at(-1),V[key(at(x,i,s))][i]));return p};
 const p=path(x),h=p[N];eq(pow(h,5),h);
 for(let s=0;s<N;s++)G[key(at(x,i,s))]=mul(pow(h,-s),p[s]);
 for(let j=i+1;j<4;j++){
 const xp=sh(x,j),q=path(xp),l=q[N],L=s=>V[key(at(x,i,s%N))][j];
 const Q=s=>mul(mul(p[s],L(s)),inv(q[s]));
 const C=s=>mul(mul(mul(V[key(at(x,i,s))][i],L(s+1)),inv(V[key(at(xp,i,s))][i])),inv(L(s)));
 const D=s=>mul(mul(p[s],C(s)),inv(p[s]));
 eq(Q(N),mul(mul(h,L(0)),inv(l)));
 for(let s=0;s<=N;s++){
 let f=L(0);for(let r=0;r<s;r++)f=mul(D(r),f);eq(f,Q(s));
 let b=Q(N);for(let r=N-1;r>=s;r--)b=mul(inv(D(r)),b);eq(b,Q(s));
 eq(mul(mul(pow(h,-s),Q(s)),pow(l,s)),mul(mul(pow(h,N-s),mul(mul(inv(h),Q(s)),l)),pow(l,-(N-s))));
 }
 }
 }
 for(const x of P)G[key(x)]=G[key(x.map((v,k)=>k<i?0:v))];
 const V0=V;V=P.map(x=>V0[key(x)].map((u,j)=>mul(mul(G[key(x)],u),inv(G[key(sh(x,j))]))));
 for(const x of P.filter(x=>x.slice(0,i).every(t=>!t))){const b=at(x,i,0);let h=e;for(let s=0;s<N;s++)h=mul(h,V0[key(at(b,i,s))][i]);eq(V[key(x)][i],h);}
 }
}
console.log({exactChecks:checks,fixtures:4});
