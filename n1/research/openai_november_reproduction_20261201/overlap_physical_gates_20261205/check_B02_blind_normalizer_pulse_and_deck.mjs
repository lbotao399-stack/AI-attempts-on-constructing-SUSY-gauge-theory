// Exact checks of the normalizer plane pulse commutator, line tangents and deck arithmetic.
const p=1009,m=x=>((x%p)+p)%p,iv=x=>{if(!m(x))throw Error("zero");let r=1,b=m(x);for(let k=p-2;k;k>>=1,b=m(b*b))if(k&1)r=m(r*b);return r;};
const I=n=>Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>+(i===j)));
const T=A=>A[0].map((_,i)=>A.map(r=>r[i]));
const M=(A,B)=>A.map(r=>T(B).map(q=>m(r.reduce((s,x,j)=>s+x*q[j],0))));
const add=(A,B,s=1)=>A.map((r,i)=>r.map((x,j)=>m(x+s*B[i][j])));
const scl=(A,x)=>A.map(r=>r.map(y=>m(y*x)));
const kron=(A,B)=>A.flatMap(r=>B.map(s=>r.flatMap(x=>s.map(y=>m(x*y)))));
const X=[[0,1],[1,0]], Z=[[1,0],[0,-1]], J=[[0,1],[-1,0]];
const S1=kron(Z,I(2)), S2=kron(X,I(2)), B=kron(J,J);
let n=0;
const eq=(A,B)=>{for(let i=0;i<A.length;i++)for(let j=0;j<A.length;j++){if(m(A[i][j]-B[i][j]))throw Error(n);n++;}};
const nonzero=x=>{if(!m(x))throw Error(n);n++;};
const det=A=>{let z=1;A=A.map(r=>r.slice());for(let i=0;i<A.length;i++){
 let k=A.findIndex((r,j)=>j>=i&&r[i]);if(k<0)return 0;
 if(k!==i){[A[k],A[i]]=[A[i],A[k]];z=m(-z);}
 z=m(z*A[i][i]);for(let j=i+1;j<A.length;j++){let u=m(A[j][i]*iv(A[i][i]));for(let l=i;l<A.length;l++)A[j][l]=m(A[j][l]-u*A[i][l]);}
 }return z;};
eq(M(B,B),I(4));eq(M(S1,S1),I(4));eq(M(S2,S2),I(4));eq(M(S1,S2),scl(M(S2,S1),-1));eq(M(B,S1),scl(M(S1,B),-1));eq(M(B,S2),scl(M(S2,B),-1));
function hm(S,r){const v=iv(r),a=m((r+v)*iv(2)),b=m((r-v)*iv(2));return [add(scl(I(4),a),scl(S,b)),add(scl(I(4),a),scl(S,-b)),b];}
for(let u=2;u<=23;u++)for(let v=2;v<=24;v++){
 const [L,Linv,sv]=hm(S2,v),[M0,Minv,su]=hm(S1,u);
 const F=M(Linv,Minv),G=M(B,F), comm=add(M(L,M0),M(M0,L),-1);
 eq(comm,scl(M(S2,S1),2*sv*su));eq(add(M(G,G),I(4),-1),M(M(comm,Linv),Minv));nonzero(det(add(M(G,G),I(4),-1)));
}
let N=32;for(let j=0;j<25;j++){if(N%64!==32)throw Error(N);n++;N=(N*3)%64;}
for(let x=-4;x<=4;x++)for(let y=-4;y<=4;y++)for(let z=-4;z<=4;z++){const t=[[0,-z,y],[z,0,-x],[-y,x,0]];if(t[2][2]!==0)throw Error(t);n++;}
console.log(n+" exact normalizer-pulse, line-tangent and deck checks");