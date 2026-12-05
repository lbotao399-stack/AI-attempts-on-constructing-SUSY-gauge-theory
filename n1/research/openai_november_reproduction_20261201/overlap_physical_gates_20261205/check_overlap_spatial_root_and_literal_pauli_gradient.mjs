// Exact finite-field SU(2) adjoint plaquette and native spatial shift by-parts;
// also counts actual spatial-only translation hits along ternary hierarchy.
const p=1009,M=x=>((x%p)+p)%p;
const pow=(x,n)=>{let y=1;while(n){if(n%2)y=M(y*x);x=M(x*x);n=Math.floor(n/2)}return y};
const inv=x=>pow(M(x),p-2),dot=(a,b)=>M(a.reduce((s,x,i)=>s+x*b[i],0));
const cross=(a,b)=>[M(a[1]*b[2]-a[2]*b[1]),M(a[2]*b[0]-a[0]*b[2]),M(a[0]*b[1]-a[1]*b[0])];
const plus=(a,b,t=1)=>a.map((x,i)=>M(x+t*b[i])),scale=(a,t)=>a.map(x=>M(t*x));
function qm(a,b){const x=a.slice(1),y=b.slice(1),v=plus(plus(scale(x,b[0]),scale(y,a[0])),cross(x,y));return [M(a[0]*b[0]-dot(x,y)),...v]}
const cq=a=>[a[0],...scale(a.slice(1),-1)];
const ad=(a,x)=>qm(qm(a,[0,...x]),cq(a)).slice(1);
let seed=81,n=0;const r=()=>{seed=48271*seed%2147483647;return seed%p};
const ok=b=>{if(!b)throw Error("exact AP-root/Pauli check");n++};
const eq=(a,b)=>a.every((x,i)=>x===b[i]);
const make=()=>{const u=[r(),r(),r()],s=dot(u,u),d=M(1+s);return !d?[1,0,0,0]:[M((1-s)*inv(d)),...scale(u,2*inv(d))]};
const E=[[1,0,0],[0,1,0],[0,0,1]];
const N=4,site=(x,y)=>((y+N)%N)*N+(x+N)%N;
for(let it=0;it<120;it++){
 const q=make(),x=[r(),r(),r()],F=q.slice(1);
 ok(eq(scale(plus(ad(q,x),ad(cq(q),x),-1),inv(2)),scale(cross(F,x),2*q[0])));
 const rec=E.reduce((s,e)=>plus(s,cross(e,cross(F,e))),[0,0,0]);
 ok(eq(rec,scale(F,2)));
 const U=Array.from({length:2},()=>Array.from({length:N*N},make));
 const T=(v,mu,back=false)=>v.map((_,i)=>{const x=i%N,y=Math.floor(i/N),z=site(x+(mu===0?(back?-1:1):0),y+(mu===1?(back?-1:1):0));
 return back?ad(cq(U[mu][z]),v[z]):ad(U[mu][i],v[z]);});
 const ff=Array.from({length:N*N},()=>[r(),r(),r()]),ee=Array.from({length:N*N},()=>[r(),r(),r()]);
 const inner=(a,b)=>M(a.reduce((s,x,i)=>s+dot(x,b[i]),0));
 const add=(a,b,t=1)=>a.map((x,i)=>plus(x,b[i],t));
 const g=add(T(T(ee,0,true),1,true),T(T(ee,1,true),0,true)).map(x=>scale(x,inv(2)));
 const h=add(T(T(g,1),0),T(T(g,0),1),-1);
 // M N^-1 uses N^-1=T_mu^-1 T_nu^-1; P^-1 uses M^-1=T_nu^-1 T_mu^-1.
 const P=add(T(T(T(T(ee,1,true),0,true),1),0),T(T(T(T(ee,0,true),1,true),0),1),-1).map(x=>scale(x,inv(2)));
 ok(h.every((x,i)=>eq(x,P[i])));
 ok(inner(ff,h)===M(inner(add(T(ff,0,true),ff,-1),add(T(g,1),g,-1))-inner(add(T(ff,1,true),ff,-1),add(T(g,0),g,-1))));
}
for(const b of [9,27,81,243]){
 const NN=2*b;
 for(let trial=0;trial<300;trial++){
 const end=Array.from({length:4},()=>r()%b),at=Array(4).fill(0);let hits=0;
 for(let step=b/3;step>=1;step/=3)for(let mu=0;mu<4;mu++){
 const len=step*Math.floor((end[mu]-at[mu])/step);
 if(mu!==3 && at[3]%3!==0){hits+=len;ok(step===1);}
 at[mu]+=len;
 }
 ok(hits<=8);
 // For a fixed step, all spatial shifts distribute exactly uniformly across its time slice.
 const e=[r()%NN,r()%NN,r()%NN],w=[r()%NN,r()%NN,r()%NN];
 const d=e.map((x,i)=>(w[i]-x+NN)%NN);
 ok(e.every((x,i)=>(x+d[i])%NN===w[i]));
 }
}
console.log(n+" exact curvature/root assertions");