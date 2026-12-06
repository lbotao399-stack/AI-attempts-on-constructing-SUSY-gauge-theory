// Exact independent polynomial and terminal reflection replay.
const p=1009, mod=x=>(x%p+p)%p, inv=x=>{let a=1,n=p-2;while(n){if(n&1)a=mod(a*x);x=mod(x*x);n>>=1;}return a;};
const Ix=n=>Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>+(i===j)));
const sc=(a,k)=>a.map(r=>r.map(x=>mod(x*k)));
const ad=(a,b)=>a.map((r,i)=>r.map((x,j)=>mod(x+b[i][j])));
const tr=a=>mod(a.reduce((s,r,i)=>s+r[i],0));
const tp=a=>a[0].map((_,j)=>a.map(r=>r[j]));
const mm=(a,b)=>a.map(r=>b[0].map((_,j)=>mod(r.reduce((s,x,k)=>s+x*b[k][j],0))));
const pow=(a,n)=>{let b=Ix(a.length);while(n--)b=mm(b,a);return b;};
const eq=(a,b)=>a.every((r,i)=>r.every((x,j)=>x===b[i][j]));
const kr=(a,b)=>a.flatMap(r=>b.map(s=>r.flatMap(x=>s.map(y=>mod(x*y)))));
const sum=(a,b)=>mod(a+b);
let count=0;const check=(b,k)=>{if(!b)throw Error(k);count++;};
const n=12,I=Ix(n),g=kr([[1,0],[0,p-1]],Ix(6));
const p0=Ix(6).map((r,i)=>r.map((_,j)=>i<2&&j<2?inv(2): +(i===j&&i>=3)));
const P=kr(Ix(2),p0);
for(let f=0;f<81;f++){
 let O=I;
 for(let k=0;k<8;k++){
  const v=Array.from({length:n},(_,i)=>mod(1+f*(i+1)+11*k*(i+4)+i*i));
  const norm=v.reduce((s,x)=>mod(s+x*x),0);if(!norm)continue;
  const R=I.map((r,i)=>r.map((x,j)=>mod(x-2*v[i]*v[j]*inv(norm))));
  O=mm(O,R);
 }
 const V=mm(g,mm(tp(O),mm(g,O))),D=sc(ad(I,V),inv(2)),H0=mm(g,D);
 check(eq(ad(mm(H0,g),mm(g,H0)),sc(mm(H0,H0),2)),"GW");
 check(eq(tp(H0),H0),"H-form");
 check(eq(mm(P,P),P),"projector");
 check(tr(H0)===tr(pow(H0,3)),"index cube");
 for(let m of [0,1,2,p-1,inv(17)])for(let tau of [0,1,2,inv(13),inv(47)]){
   const a=mod(1-m), H=ad(sc(H0,a),mm(g,ad(sc(I,m),sc(P,tau))));
   const rhs=mod((1-m*m*m)*tr(H0)+3*a*tau*(1+m+tau)*tr(mm(H0,P)));
   check(tr(pow(H,3))===rhs,"exact mass/contact cubic trace");
 }
}
// Four mutually anticommuting Hermitian gammas over F_1009 (i is a square root of -1).
const im=Array.from({length:p},(_,i)=>i).find(x=>mod(x*x)===p-1);
const X=[[0,1],[1,0]], Y=[[0,mod(-im)],[im,0]], Z=[[1,0],[0,p-1]], E=Ix(2);
const G=[kr(X,E),kr(Y,E),kr(Z,X),kr(Z,Y)];
for(let a=0;a<4;a++)for(let b=0;b<4;b++)check(eq(ad(mm(G[a],G[b]),mm(G[b],G[a])),sc(Ix(4),a===b?2:0)),"Clifford");
const S=sc(mm(mm(G[0],G[1]),G[2]),im),G5=G.reduce(mm);
check(eq(mm(S,S),Ix(4)),"reflection square");
for(let k=0;k<4;k++)check(eq(mm(mm(S,G[k]),S),sc(G[k],k===3?-1:1)),"reflection gamma");
check(eq(mm(mm(S,G5),S),sc(G5,-1)),"reflection chirality");
// Actual n=6 mod 12 compatible geometry and the terminal's spectator factor.
for(let b of [3,9,27,81])for(let M of [2,6,10]){const N=b*M;
 for(let j=0;j<N;j++)for(let k=0;k<N;k++){
    const r=x=>(b-1-x+N)%N, P3=(x,y)=>+(Math.floor(x/b)===Math.floor(y/b));
    check(P3(j,k)===P3(r(j),r(k)),"actual nonwrapping constant-cell kernel");
 }
 for(let j=0;j<N;j++){const r=x=>(b-1-x+N)%N;check(r((j+1)%N)===(r(j)+N-1)%N,"actual spectator lattice involution");}
}
console.log(count+" exact modular Clifford/GW/trace and native cell-geometry checks");
