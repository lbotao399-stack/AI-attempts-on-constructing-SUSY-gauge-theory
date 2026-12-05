let checks=0; function ck(x){if(!x)throw Error('check '+checks);checks++}
const mod=(x,p)=>((x%p)+p)%p;
for(let l=2;l<=17;l++)for(let k=2;k<=8;k+=2){
 const N=k*l,Q=l*l;let plus=0,minus=0;
 for(let x=0;x<N;x++)for(let y=0;y<N;y++){
 const f=t=>Math.min(t,N-t);
 const P=f((x+1)%N)-f(x);
 ck(P===((x<N/2)?1:-1));if(P===1)plus++;else minus++;
 const gx=-l*Math.floor(x/l)*y,gxN=-l*Math.floor(((x+1)%N)/l)*y;
 const gy=-l*Math.floor(x/l)*((y+1)%N);
 const u1=x%l===l-1?-l*(y%l):0,u2=x%l;
 ck(mod(gx+u1-gxN,Q)===mod(x===N-1?-N*y:0,Q));
 ck(mod(gx+u2-gy,Q)===mod(x,Q));
 }
 ck(plus===minus&&plus+minus===N*N);
}
const P=1009, I=Array.from({length:P},(_,i)=>i).find(i=>mod(i*i,P)===P-1);
const e=[[1,0],[0,1]],s1=[[0,1],[1,0]],s2=[[0,-I],[I,0]],s3=[[1,0],[0,-1]];
const kr=(A,B)=>A.flatMap(r=>B.map(v=>r.flatMap(x=>v.map(y=>mod(x*y,P)))));
const mm=(A,B)=>A.map(r=>B[0].map((_,j)=>mod(r.reduce((s,x,k)=>s+x*B[k][j],0),P)));
const sc=(A,c)=>A.map(r=>r.map(x=>mod(x*c,P)));
const ad=(A,B)=>A.map((r,j)=>r.map((x,k)=>mod(x+B[j][k],P)));
const ac=(A,B)=>ad(mm(A,B),mm(B,A));
const G=[kr(s1,s1),kr(s1,s2),kr(s1,s3),kr(s2,e)],G5=mm(mm(mm(G[0],G[1]),G[2]),G[3]),K=sc(mm(G5,G[0]),I), Id=kr(e,e);
const zer=A=>A.every(r=>r.every(x=>x===0));
ck(zer(ad(mm(K,K),sc(Id,-1))));ck(zer(ac(K,G5)));
for(let i=1;i<4;i++)ck(zer(ac(K,mm(G5,G[i]))));
if(typeof console!=="undefined")console.log(checks+" exact identities");checks
