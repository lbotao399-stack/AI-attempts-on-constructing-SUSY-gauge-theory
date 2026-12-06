// B02 first thermal variation on the literal constant-space AP Wilson block.
const m=1009, inv2=505, M=x=>((x%m)+m)%m;
const r=n=>Array.from({length:n},(_,i)=>i);
const tr=A=>A[0].map((_,j)=>A.map(row=>row[j]));
const mul=(A,B)=>A.map(row=>B[0].map((_,j)=>M(row.reduce((a,x,k)=>a+x*B[k][j],0))));
const map=(A,f)=>A.map((row,i)=>row.map((x,j)=>M(f(x,i,j))));
const z=n=>r(n).map(()=>r(n).map(()=>0));
const eq=(a,b)=>{if(M(a-b)!==0)throw Error("exact AP tangent failure");checks++};
let checks=0;
for(const T of [4,6,8])for(let seed=0;seed<5;seed++){
 const n=6*T,J=(h,t,c)=>h*3*T+t*3+c;
 const U=z(n), Dt=z(n), Ds=z(n);
 for(const h of [0,1])for(const t of r(T)){
   const tj=(t+(h===0?1:T-1))%T, e=h===0?t:tj,p=(seed+e)%3;
   const s=(t===T-1&&h===0)||(t===0&&h===1)?-1:1;
   const col=r(3).map(c=>(c+p)%3);
   const f=c=>c===(e+seed)%3?1:-1;
   const R=r(3).map(c=>r(3).map(j=>j===col[c]?f(c):0));
   const a=1+e+seed,b=2+2*e+seed,c=3+e+3*seed;
   const A=[[0,-a,-b],[a,0,-c],[b,c,0]];
   const E=mul(R,A);
   for(const i of r(3))for(const j of r(3)){
     U[J(h,t,i)][J(h,tj,j)]=M(s*(h===0?R[i][j]:R[j][i]));
     Dt[J(h,t,i)][J(h,tj,j)]=M(s*(h===0?E[i][j]:E[j][i]));
   }
 }
 for(const t of r(T))for(const i of r(3))for(const j of r(3)){
    Ds[J(0,t,i)][J(1,t,j)]=M(4+11*t+17*i+31*j+seed);
    Ds[J(1,t,i)][J(0,t,j)]=M(7+13*t+19*i+43*j+seed);
 }
 const differential=A=>{
    const B=mul(mul(U,tr(A)),U);
    return map(A,(x,i,j)=>inv2*(x-B[i][j]));
 };
 const dT=differential(Dt), dS=differential(Ds), d=differential(map(Dt,(x,i,j)=>x+Ds[i][j]));
 for(const i of r(n))for(const j of r(n)){
    eq(dT[i][j],Dt[i][j]);
    if(Math.floor(i/(3*T))===Math.floor(j/(3*T))){
      eq(dS[i][j],0);
      eq(d[i][j],Dt[i][j]);
    }
 }
 // The Pfaffian's two wrong products only see zero leading factors.
 const alt=(a,b,c,e)=>M(a[0]*b[1]+a[1]*b[0]-c[0]*e[1]-c[1]*e[0]);
 for(let k=0;k<80;k++){
    const a=[k+17,23*k+7],b=[5*k+9,91*k+13],c=[0,k+2],e=[0,k+3],f=[0,2*k+4],g=[0,k+5];
    const pf=(u,v,w,x,y,z)=>M(u*v-w*x+y*z);
    const q=(a,t)=>M(a[0]+t*a[1]);
    const E=t=>pf(q(a,t),q(b,t),q(c,t),q(e,t),q(f,t),q(g,t));
    eq(inv2*(E(1)-E(-1)),alt(a,b,c,e));
 }
}
console.log(`${checks} exact B02 AP first-variation checks passed.`);
