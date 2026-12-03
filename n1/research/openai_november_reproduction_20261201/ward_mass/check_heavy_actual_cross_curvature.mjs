// Exact spin-channel and AP-lift/commutator checks.
const I=[1,0], Z=[0,0], J=[0,1];
const g0=[[I,Z,Z,Z],[Z,I,Z,Z],[Z,Z,[-1,0],Z],[Z,Z,Z,[-1,0]]];
const sigmas=[[[Z,I],[I,Z]],[[Z,[0,-1]],[J,Z]],[[I,Z],[Z,[-1,0]]]];
function cp(a,b){return [a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]];}
const gs=[g0,...sigmas.map(s=>Array.from({length:4},(_,i)=>Array.from({length:4},(_,j)=>i<2&&j>=2?cp([0,-1],s[i][j-2]):i>=2&&j<2?cp(J,s[i-2][j]):Z)))];
const id=Array.from({length:4},(_,i)=>Array.from({length:4},(_,j)=>i===j?I:Z));
const mm=(a,b)=>a.map(row=>b[0].map((_,j)=>row.reduce((s,v,k)=>{let t=cp(v,b[k][j]);return[s[0]+t[0],s[1]+t[1]]},Z)));
const neg=a=>a.map(r=>r.map(z=>[-z[0],-z[1]]));
const eq=(a,b)=>a.every((r,i)=>r.every((z,j)=>z[0]===b[i][j][0]&&z[1]===b[i][j][1]));
const word=(u)=>u.reduce((s,k)=>mm(s,gs[k]),id);
const tr=M=>M.reduce((s,row,j)=>[s[0]+row[j][0],s[1]+row[j][1]],Z);
let spin=0; 
for(let i=1;i<4;i++)for(let j=1;j<4;j++)for(let k=j+1;k<4;k++){
 const E=word([0,i]),B=word([j,k]);
 const l1=neg(mm(B,E)),l2=mm(E,B);
 const q1=neg(mm(mm(B,g0),E)),q2=mm(mm(E,g0),B);
 for(const L of [l1,l2,q1,q2])for(const probe of [id,g0])if(tr(mm(L,probe)).some(Boolean))throw Error('scalar/time spin survived');
 if(i===j){if(!eq(q1,gs[k])||!eq(q2,neg(gs[k])))throw Error('j overlap');}
 else if(i===k){if(!eq(q1,neg(gs[j]))||!eq(q2,gs[j]))throw Error('k overlap');}
 else if(!eq(q1,q2))throw Error('disjoint triple order');
 spin+=8;
}
let seed=704321;function rnd(n){seed=(Math.imul(1664525,seed)+1013904223)>>>0;return (seed>>>12)%n;}
let ap=0;
for(let N=3;N<30;N++)for(let l=0;l<10;l++){
 const T=Array.from({length:N},()=>Array(N).fill(0));
 for(let i=0;i<N;i++)T[i][(i+1)%N]=(i===N-1?-1:1)*(rnd(2)?1:-1);
 const Td = T[0].map((_,i)=>T.map(y=>y[i]));
 const X=Array.from({length:N},()=>Array.from({length:N},()=>rnd(39)-19));
 const sp=Array.from({length:N},()=>rnd(61)-30); let k=1+rnd(N-1);
 const b=r=>{const i=((r%N)+N)%N;return sp[i]*((r-i)/N%2===0?1:-1);};
 const ix=r=>((r%N)+N)%N;
 const prod=(A,B,i,j)=>A[i].reduce((s,v,k)=>s+v*B[k][j],0);
 const diff=(A,B,i,j)=>prod(A,B,i,j)-prod(B,A,i,j);
 let lhs=0,rhs=0;
 for(let q=0;q<N;q++){
   const h=q+k,hi=ix(h),qi=ix(q);
   const d2=r=>T[ix(r)][ix(r+1)]*b(r+1)-Td[ix(r)][ix(r-1)]*b(r-1);
   lhs+=d2(h)*X[hi][qi]*b(q)+b(h)*X[hi][qi]*d2(q);
   rhs+=b(h)*(diff(Td,X,hi,ix(q-1))*b(q-1)-diff(T,X,hi,ix(q+1))*b(q+1));
 }
 if(lhs!==rhs)throw Error("AP reindex");
 ap++;
}

let bianchi=0;
for(let n=3;n<9;n++)for(let l=0;l<8;l++){
 const V=n**3;
 const sh=(r,i,d)=>{const p=n**i,a=Math.floor(r/p)%n;return r+((a+d+n)%n-a)*p;};
 const a=Array.from({length:3},()=>Array.from({length:V},()=>rnd(63)-31));
 const p=(i,j,r)=>a[j][sh(r,i,1)]-a[j][r]-a[i][sh(r,j,1)]+a[i][r];
 const f=(i,j,r)=>p(i,j,r)+p(i,j,sh(r,i,-1))+p(i,j,sh(r,j,-1))+p(i,j,sh(sh(r,i,-1),j,-1));
 const s=(i,j,k,r)=>f(j,k,sh(r,i,1))-f(j,k,sh(r,i,-1));
 for(let r=0;r<V;r++){
   const e=s(0,1,2,r)+s(2,0,1,r)-s(1,0,2,r);
   if(e) throw Error('linear clover Bianchi sign');
   const avg=(i,r)=>a[i][r]+a[i][sh(r,i,-1)];
   if(f(0,1,r)!==(avg(1,sh(r,0,1))-avg(1,sh(r,0,-1)))-(avg(0,sh(r,1,1))-avg(0,sh(r,1,-1)))) throw Error('four-leaf/centered mismatch');
   bianchi+=2;
 }
}
console.log({spin,ap,bianchi});


