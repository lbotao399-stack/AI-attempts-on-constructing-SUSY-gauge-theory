const p=1009,m=x=>((x%p)+p)%p;
const pw=(x,n)=>{let y=1;for(;n;n>>=1,x=m(x*x))if(n&1)y=m(y*x);return y};const iv=x=>pw(x,p-2);
const mat=(a,b,f)=>Array.from({length:a},(_,i)=>Array.from({length:b},(_,j)=>m(f(i,j))));
const tr=A=>mat(A[0].length,A.length,(i,j)=>A[j][i]), add=(A,B,sg=1)=>mat(A.length,A[0].length,(i,j)=>A[i][j]+sg*B[i][j]);
const mm=(A,B)=>mat(A.length,B[0].length,(i,j)=>A[i].reduce((s,x,k)=>s+x*B[k][j],0)), kr=(A,B)=>mat(A.length*B.length,A[0].length*B[0].length,(i,j)=>A[Math.floor(i/B.length)][Math.floor(j/B[0].length)]*B[i%B.length][j%B[0].length]);
const id=n=>mat(n,n,(i,j)=>+(i===j)), sc=(A,c)=>mat(A.length,A[0].length,(i,j)=>c*A[i][j]);
function reduce(A,aug=false){const n=A.length, B=A.map((r,i)=>aug?[...r,...id(n)[i]]:[...r]);let k=0;for(let j=0;j<A[0].length;j++){let i=B.findIndex((row,r)=>r>=k&&row[j]);if(i<0)continue;[B[k],B[i]]=[B[i],B[k]];const q=iv(B[k][j]);B[k]=B[k].map(x=>m(x*q));for(let r=0;r<n;r++)if(r!==k){const v=B[r][j];B[r]=B[r].map((x,l)=>m(x-v*B[k][l]));}k++;}return aug?(k===n?B.map(x=>x.slice(n)):null):k;}
let tests=0, skips=0;
const i=469,e2=439,half=iv(2),sx=[[0,1],[1,0]], sy=[[0,m(-i)],[i,0]],sz=[[1,0],[0,m(-1)]],g2=kr(sy,sy),g3=kr(sy,sz),g4=kr(sx,id(2));
const J1=mat(3,3,(a,b)=>a===b?1-a:0),Jp=mat(3,3,(a,b)=>a+1===b?e2:0),Jm=tr(Jp),J2=sc(add(Jp,Jm),half),J3=sc(add(Jp,Jm,-1),-i*half),K=add(kr(g2,J2),kr(g3,J3));
for(let e=1;e<=90;e++)for(let s of [-1,1]){
const freq=add(J1,sc(id(3),s));const H=add(kr(g4,freq),sc(K,e));
if(reduce(H)!==10)throw Error("continuum charged block ranks");
tests++;
}
for(let k=1;k<=750;k++){
const f=(i,j,s)=>m(k*k*(i+j*7+s)+31*k*(i*i+j+s)+19*j*j);
const D=mat(4,4,(i,j)=>i===j?f(i,j,19)||1:0), Di=reduce(D,true), H=mat(3,4,(i,j)=>f(i,j,7)), L=mat(3,4,(i,j)=>f(i,j,3)), tau=f(2,5,11)||1;
const X=add(id(3),sc(mm(mm(H,Di),tr(H)),tau)),Xi=reduce(X,true),HD=add(D,sc(mm(tr(H),H),tau)),HDi=reduce(HD,true);if(!Xi||!HDi){skips++;continue;}
const B=sc(mm(tr(L),H),tau), CP=add(sc(mm(tr(L),L),tau),mm(mm(B,HDi),tr(B)),-1), W=sc(mm(mm(tr(L),Xi),L),tau);
for(let i=0;i<4;i++)for(let j=0;j<4;j++){if(CP[i][j]!==W[i][j])throw Error("Gauss top Schur");tests++;}
} console.log(JSON.stringify({tests,skips}));
