const p=1009,m=x=>((x%p)+p)%p;
const iv=x=>{if(!m(x))throw Error("zero");let y=1,z=m(x);for(let i=p-2;i;i>>=1,z=m(z*z))if(i&1)y=m(y*z);return y;};
const A=(d,e,f)=>Array.from({length:d},(_,i)=>Array.from({length:e},(_,j)=>m(f(i,j))));
const I=d=>A(d,d,(i,j)=>i===j?1:0), tr=M=>A(M[0].length,M.length,(i,j)=>M[j][i]);
const mul=(M,N)=>A(M.length,N[0].length,(i,j)=>M[i].reduce((s,x,k)=>s+x*N[k][j],0));
const add=(M,N,c=1)=>A(M.length,M[0].length,(i,j)=>M[i][j]+c*N[i][j]);
const scal=(M,c)=>A(M.length,M[0].length,(i,j)=>c*M[i][j]);
const inv=M=>{let d=M.length,B=M.map((r,i)=>[...r,...I(d)[i]]);for(let i=0;i<d;i++){const k=B.findIndex((r,j)=>j>=i&&r[i]);if(k<0)return null;[B[k],B[i]]=[B[i],B[k]];const t=iv(B[i][i]);B[i]=B[i].map(x=>m(x*t));for(let j=0;j<d;j++)if(j!==i){const a=B[j][i];B[j]=B[j].map((x,l)=>m(x-a*B[i][l]));}}return B.map(r=>r.slice(d));};
let ncheck=0,ar=0;
const eq=(M,N)=>{for(let i=0;i<M.length;i++)for(let j=0;j<M[0].length;j++){if(m(M[i][j]-N[i][j]))throw Error(ncheck);ncheck++;}};
const sinc=t=>{const v=iv(1+t*t);return [m(2*t*v),m((1-t*t)*v)];};const defect=(G,alpha)=>{let T=add(I(G.length),G,-1);return add(add(scal(add(G,tr(G)),iv(2)),mul(tr(G),G),-1),mul(tr(T),T),-alpha);};
for(let k=1;k<16;k++)for(let l=1;l<10;l++)for(let a=1;a<10;a++){
 const N=6,R=2,Q=A(R,N,(i,j)=>{const [s,c]=sinc(i?k:l);return j===i?s:j===i+2?c:0;}),P=mul(tr(Q),Q),F=add(I(N),P,-1);
 const D=A(N,N,(i,j)=>{const [s,c]=sinc((i>>1)===0&&k%2===0?0:k+(i>>1));return i===j?m((1-c)*iv(2)):j===(i^1)?m(s*iv(2)*(i%2?-1:1)):0;});
 const S=inv(add(D,P,a)),T=inv(add(D,I(N),a));if(!S||!T)continue;
 const G=scal(mul(mul(Q,S),tr(Q)),a),W=scal(T,a),GF=mul(mul(Q,W),tr(Q));
 eq(mul(Q,tr(Q)),I(R));eq(defect(G,a),A(R,R,()=>0));
 eq(defect(W,a),A(N,N,()=>0));
 const Z=mul(mul(F,W),tr(Q));eq(defect(GF,a),scal(mul(tr(Z),Z),1+a));++ar;
}
console.log(ncheck+" exact compressed GW variance assertions, in "+ar+" finite-field pivots");
