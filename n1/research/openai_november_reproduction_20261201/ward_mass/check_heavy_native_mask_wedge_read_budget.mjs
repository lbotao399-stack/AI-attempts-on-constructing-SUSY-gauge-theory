const I=[1n,0n,1n], a=(p,q)=>p.map((x,k)=>x+q[k]),s=(p,q)=>p.map((x,k)=>x-q[k]),m=(p,t)=>p.map(x=>x*t),dt=([x,y,z])=>x*z-y*y,adj=([x,y,z])=>[z,-y,x],tr=([x,y,z],[X,Y,Z])=>x*X+2n*y*Y+z*Z;
const ps=([x,y,z])=>x>=0n&&z>=0n&&x*z>=y*y, outer=(x,y)=>[x*x,x*y,y*y];
let seed=902213,checks=0;const rand=()=>BigInt((((seed=(Math.imul(seed,1664525)+1013904223)>>>0)>>>8)%17)-8);
const gram=()=>a(outer(rand(),rand()),outer(rand(),rand()));
const ck=(v)=>{if(!v)throw Error("area budget");checks++};
for(let i=0;i<12500;i++){
 const J=gram(), L=gram(), F=gram(), R=gram(), E=gram(), M=a(J,L), g=a(M,a(F,R)), gp=a(g,E);
 const cap=(G,J)=>dt(G)-dt(s(G,J)), loss=cap(g,J);
 ck(loss===tr(adj(g),J)-dt(J)); ck(loss>=0n&&loss<=cap(gp,J));
 ck(cap(gp,J)<=cap(gp,M)); ck(cap(gp,M)<=dt(gp));
 const B=s(g,J);
 ck(ps(B)&&ps(s(g,B))&&cap(g,s(g,B))===dt(g)-dt(B));
 const inc=gram(), S=a(s(gp,M),m(inc,6n)), G=a(S,M), t=BigInt(i%7), lp=cap(G,M);
 const upd=cap(G,a(M,m(inc,t)));
 ck(upd===lp+t*tr(adj(S),inc)-t*t*dt(inc));
 ck(upd>=lp&&upd<=dt(G));
}
console.log(checks+" exact 2x2 Loewner area, optimistic blank-mask and integration-budget checks");
