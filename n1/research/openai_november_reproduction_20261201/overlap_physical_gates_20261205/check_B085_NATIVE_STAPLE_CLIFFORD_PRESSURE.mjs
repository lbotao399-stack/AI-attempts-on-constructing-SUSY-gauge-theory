// Exact rational/integer Clifford algebra and local gradient replay.
// A real 8-component representation is a realification of the 4-dimensional Euclidean one.
// Checks are algebraic; they do not certify thermodynamic pressure.
const I=n=>Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>i===j?1:0));
const T=a=>a[0].map((_,j)=>a.map(x=>x[j]));
const mm=(a,b)=>a.map(row=>b[0].map((_,j)=>row.reduce((s,v,k)=>s+v*b[k][j],0)));
const plus=(a,b,t=1)=>a.map((row,i)=>row.map((x,j)=>x+t*b[i][j]));
const sc=(a,t)=>a.map(r=>r.map(x=>t*x));
const tr=a=>a.reduce((s,x,i)=>s+x[i],0);
const comm=(a,b)=>plus(mm(a,b),mm(b,a),-1);
const kron=(a,b)=>a.flatMap(row=>b.map(rr=>row.flatMap(x=>rr.map(y=>x*y))));
const Z=[[1,0],[0,-1]], X=[[0,1],[1,0]], J=[[0,-1],[1,0]], q=I(2);
const G=[kron(q,kron(X,q)),kron(J,kron(J,q)),kron(q,kron(Z,X)),kron(J,kron(Z,J))],
      gamma5=G.reduce(mm);
let n=0; const ck=s=>{if(!s)throw Error("replay at "+n);n++};
const eq=(a,b)=>a.forEach((row,i)=>row.forEach((v,j)=>ck(v===b[i][j])));
for(let i=0;i<4;i++)for(let j=0;j<4;j++)eq(plus(mm(G[i],G[j]),mm(G[j],G[i])),sc(I(8),2*(i===j)));
eq(mm(gamma5,gamma5),I(8));
const d=3,N=8*d, id=I(N), site=I(d), Gam=kron(gamma5,site),zero=()=>sc(id,0);
const conj=a=>mm(mm(Gam,a),Gam);
const spinTrace=(B,K)=>Array.from({length:d},(_,i)=>Array.from({length:d},(_,j)=>
B.reduce((sum,row,b)=>sum+row.reduce((t,z,a)=>t+z*K[b*d+i][a*d+j],0),0)));
const signed=(seed,step)=>Array.from({length:d},(_,i)=>Array.from({length:d},(_,j)=>
 j===((step%2?-i:i)+seed+2*step+3*d)%d ? ((i*i+seed*3+i*step+step*Math.floor(seed/2))%5<2?-1:1):0));
const cliff=[];for(let i=0;i<4;i++)for(let j=i+1;j<4;j++)cliff.push(mm(G[i],G[j]));
for(let seed=0;seed<24;seed++){
 const U=Array.from({length:4},(_,j)=>signed(seed+j*j,j+1));
 const L=U.map(u=>plus(plus(sc(I(d),2),u,-1),T(u),-1)).reduce((a,b)=>plus(a,b));
 const d0=U.map(u=>plus(u,T(u),-1));
 const M=G.reduce((a,g,i)=>plus(a,kron(g,d0[i])),kron(I(8),plus(L,sc(I(d),2),-1)));
 const B=mm(T(M),M), C1=G.reduce((a,g,i)=>plus(a,kron(g,comm(L,d0[i]))),zero());
 eq(plus(B,conj(B),-1),sc(C1,2));
 let R=Array.from({length:N},(_,i)=>Array.from({length:N},(_,j)=>((i*i+3*i*j+17*j+seed*i+seed*j*j)%13)-6));
 const Om=mm(R,T(R)), GJ=plus(id,kron(G[seed%4],plus(U[0],sc(site,1),-1))),
 K=mm(mm(GJ,Om),T(GJ)), P2=cliff.reduce((a,g)=>plus(a,kron(g,spinTrace(g,K))),zero());
 let C2=zero();for(let j=0;j<6;j++) C2=plus(C2,kron(cliff[j],d0[(j+seed)%4]));
 ck(2*tr(mm(C1,K))===tr(mm(C1,plus(K,conj(K),-1))));
 ck(8*tr(mm(C2,K))===tr(mm(C2,P2)));
 const Jt=conj(GJ), OmP=plus(Om,conj(Om)), OmM=plus(Om,conj(Om),-1), 
 jXj=(j,a)=>mm(mm(j,a),T(j));
 eq(sc(plus(K,conj(K),-1),2),plus(plus(jXj(GJ,OmM),jXj(Jt,OmM)),plus(jXj(GJ,OmP),jXj(Jt,OmP),-1)));
 const a=kron(I(8),plus(site,U[1],-1)), B1=kron(I(8),comm(U[2],U[3]));
 const p=tr(mm(plus(mm(T(a),B1),mm(T(B1),a)),K)),
       ea=tr(mm(mm(T(a),a),K)), eb=tr(mm(mm(T(B1),B1),K));
 ck(p*p<=4*ea*eb);
 const D=plus(id,kron(G[2],d0[1]));
 const E=mm(T(D),D);
 eq(E,conj(E));ck(2*tr(mm(Om,E))===tr(mm(OmP,E)));
 const Q=mm(mm(plus(id,T(D),-1),OmP),plus(id,D,-1));
 const Qrhs=plus(plus(comm(plus(D,T(D),-1),OmP),mm(T(D),comm(OmP,D))),mm(D,comm(OmP,T(D))),-1);
 eq(plus(Q,conj(Q),-1),Qrhs);
 const Q0=mm(mm(plus(id,T(D),-1),E),plus(id,D,-1));eq(Q0,conj(Q0));
}
console.log(n+" exact Clifford Ward checks");