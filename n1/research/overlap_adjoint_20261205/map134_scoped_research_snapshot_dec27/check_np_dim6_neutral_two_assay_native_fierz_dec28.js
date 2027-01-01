// Native exact integer complex Grassmann Fierz replay, 3 colors/4 spins
const C=(r=0,i=0)=>[r,i], add=([a,b],[c,d])=>[a+c,b+d], mul=([a,b],[c,d])=>[a*c-b*d,a*d+b*c], sc=(s,[a,b])=>[s*a,s*b], nz=([a,b])=>a||b;
const J=[[0,1],[-1,0]], sig=[[[C(),C(1)],[C(1),C()]],[[C(),C(0,-1)],[C(0,1),C()]],[[C(1),C()],[C(),C(-1)]]];
const M=sig.map(S=>J.map((row,a)=>row.map((_,b)=>row.reduce((t,j,k)=>add(t,sc(j,mul(C(0,1),S[k][b]))),C()))));M.push(J.map(row=>row.map(v=>C(-v))));
let P=()=>new Map();function acc(p,k,v){let z=add(p.get(k)||C(),v);if(nz(z))p.set(k,z);else p.delete(k);}
function prod(p,q){let z=P();for(let [x,a] of p)for(let[y,b]of q){if(x&y)continue;let n=0;for(let j=0;j<12;j++)if(x>>j&1)for(let k=0;k<j;k++)if(y>>k&1)n++;acc(z,x|y,sc(n%2?-1:1,mul(a,b)));}return z;}
function plus(...ps){let z=P();for(let p of ps)for(let [k,v]of p)acc(z,k,v);return z;}
function scale(p,s){let z=P();for(let [k,v]of p)acc(z,k,sc(s,v));return z;}
function letter(a,i){return new Map([[1<<(4*a+i),C(1)]]);}
function bil(a,b,T,left=0,right=2){let z=P();for(let i=0;i<2;i++)for(let j=0;j<2;j++){let p=prod(letter(a,left+i),letter(b,right+j));for(let[k,v]of p)acc(z,k,mul(v,T[i][j]));}return z;}
let JE=J.map(row=>row.map(v=>C(v)));let A=P(),B=P();for(let a=0;a<3;a++)for(let b=0;b<3;b++){A=plus(A,prod(bil(a,a,JE,0,0),bil(b,b,JE,2,2)));B=plus(B,prod(bil(a,b,JE,0,0),bil(a,b,JE,2,2)));}
let K=P(),R=P();let eps=(a,b,c)=>a==b||b==c||a==c?0:((a-b)*(b-c)*(c-a)>0?1:-1);
for(let m of M){let r=plus(...[0,1,2].map(a=>bil(a,a,m)));R=plus(R,prod(r,r));for(let c=0;c<3;c++){let j=P();for(let a=0;a<3;a++)for(let b=0;b<3;b++)j=plus(j,scale(bil(a,b,m),eps(a,b,c)));K=plus(K,prod(j,j));}}
for(let a=0;a<2;a++)for(let b=0;b<2;b++)for(let c=0;c<2;c++)for(let d=0;d<2;d++){let z=M.reduce((s,m)=>add(s,mul(m[a][c],m[b][d])),C());if(nz(add(z,C(-2*J[a][b]*J[c][d]))))throw Error("Clifford");}
if(plus(K,scale(A,2),scale(B,-2)).size)throw Error("adjoint Fierz");
if(plus(R,scale(B,2)).size)throw Error("neutral singlet Fierz");
if(A.size==0||B.size==0||plus(A,scale(B,-1)).size==0)throw Error("rank");
console.log(JSON.stringify({A_monomials:A.size,B_monomials:B.size,K_monomials:K.size,R_monomials:R.size,identities:["sum(M_M)=2JJ","K=-2(A-B)","R0_unscaled_before_half=-2 B"]}));