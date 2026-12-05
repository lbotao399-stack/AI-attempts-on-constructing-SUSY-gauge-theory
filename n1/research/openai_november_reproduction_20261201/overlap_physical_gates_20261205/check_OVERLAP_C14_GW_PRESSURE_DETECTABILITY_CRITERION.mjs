// Native quaternionic gain tested with exact Clifford matrix algebra and paired determinant bounds.
let n=0;const chk=x=>{if(!x) throw Error('check '+n);n++};
const p=1009,mod=x=>((x%p)+p)%p,i=Array.from({length:p},(_,x)=>x).find(x=>mod(x*x)===p-1);
const id=[[1,0],[0,1]],p1=[[0,1],[1,0]],p2=[[0,-i],[i,0]],p3=[[1,0],[0,-1]];
const K=(A,B)=>A.flatMap(r=>B.map(q=>r.flatMap(a=>q.map(b=>mod(a*b)))));
const M=(A,B)=>A.map(r=>B[0].map((_,j)=>mod(r.reduce((z,x,k)=>z+x*B[k][j],0))));
const scale=(A,s)=>A.map(r=>r.map(x=>mod(x*s))), eq=(A,B)=>A.every((r,i)=>r.every((x,j)=>x===B[i][j]));
const G=[K(p1,p1),K(p1,p2),K(p1,p3),K(p2,id)], U=M(G[1],G[3]), Id=K(id,id);
chk(eq(M(U,U),scale(Id,-1)));
G.forEach((g,k)=>chk(eq(M(U,scale(g,k===1||k===3?-1:1)),M(g,U))));
for(let a=0n;a<30n;a++)for(let b=0n;b<20n;b++)for(let d=0n;d<8n;d++){
 const x=[a,b,d]; const D=x.reduce((s,u)=>s*(1n+u),1n), tr=2n*x.reduce((s,u)=>s+u,0n);
 chk(2n*D>=2n+tr);
}
if(typeof console!=="undefined") console.log(n+" exact assertions"); n
