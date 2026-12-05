const zeros=n=>Array.from({length:n},()=>Array(n).fill(0n));
const tr=A=>A[0].map((_,j)=>A.map(r=>r[j]));
function mul(A,B){const n=A.length,C=zeros(n);for(let i=0;i<n;i++)for(let k=0;k<n;k++)if(A[i][k])for(let j=0;j<n;j++)C[i][j]+=A[i][k]*B[k][j];return C;}
const rot=(j)=>[[[1n,0n],[0n,1n]],[[0n,-1n],[1n,0n]],[[-1n,0n],[0n,-1n]],[[0n,1n],[-1n,0n]]][j&3];
let ncheck=0;
for(const t of [4,6,8])for(let seed=0;seed<16;seed++)for(const d of [1,-1]){
 const n=4*t, B=zeros(n),A=zeros(n), cut=new Set([t/2-1,t-1]);
 const idx=(a,x,c)=>4*a+2*x+c;
 const cuts=(r)=>d===1?cut.has(r):cut.has((r+t-1)%t);
 for(let a=0;a<t;a++)for(let x=0;x<2;x++)for(let i=0;i<2;i++){
  B[idx(a,x,i)][idx(a,x,i)]=1n;B[idx(a,x,i)][idx(a,1-x,i)]=-1n;
  const s=(a+d+t)%t, r=cuts(a)?rot(seed+3*x+a):rot(0),sg=Math.abs(s-a)>1?-1n:1n;
  for(let j=0;j<2;j++)A[idx(a,x,i)][idx(s,x,j)]=sg*r[i][j];
 }
 const X=B.map((r,i)=>r.map((v,j)=>v-A[i][j])), H=mul(tr(X),X);let Y=X;
 const dst=a=>cuts((a-d+t)%t);
 for(let k=0;k<5;k++){
 for(let a=0;a<t;a++)for(let b=0;b<t;b++)if(!cuts(a)||!dst(b))for(let i=0;i<2;i++)for(let j=0;j<2;j++){
   let z=0n;for(let x=0;x<2;x++)for(let y=0;y<2;y++)z+=Y[idx(a,x,i)][idx(b,y,j)]+A[idx(a,x,i)][idx(b,y,j)];
   if(z!==0n)throw Error('exact constant-sheet shielding');ncheck++;
 }
 Y=mul(Y,H);
 }
}
const fuse=(a,b)=>{const c=Array(a.length+b.length-1).fill(0);
for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)for(let k=Math.abs(i-j);k<=i+j;k++)c[k]+=a[i]*b[j];return c;};
const single=fuse([2,2],[2,2]), full=fuse(single,single);
if(String(single)!=='8,12,4'||full[0]!==224)throw Error('active singlet dimension');
console.log(ncheck+2);
