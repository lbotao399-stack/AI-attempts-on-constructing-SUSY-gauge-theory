let count=0, paircount=0, cancelcount=0;
const n=6,D=16n, aa=[-1n,2n,3n], bi=[16n,-8n,5n];
const cross=[];for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)if((i>>1)!==(j>>1))cross.push([i,j]);
function go(B,rows){if(!rows.length)return [{w:1n,T:0}];let a=rows[0],out=[];for(let z=1;z<rows.length;z++){let b=rows[z],q=B[a][b];if(!q)continue;let t=(a>>1)===(b>>1)?0:(1<<(a>>1))|(1<<(b>>1));for(let r of go(B,rows.filter((_,i)=>i!==0&&i!==z)))out.push({w:(z%2?1n:-1n)*q*r.w,T:t|r.T})}return out}
const abs=x=>x<0n?-x:x, pop=x=>{let n=0;while(x){n+=x&1;x>>=1}return n};
for(let mask=0;mask<1<<cross.length;mask++){
 let B=Array.from({length:n},()=>Array(n).fill(0n));
 for(let i=0;i<3;i++){B[2*i][2*i+1]=bi[i];B[2*i+1][2*i]=-bi[i]}
 for(let k=0;k<cross.length;k++)if(mask>>k&1){let [i,j]=cross[k];B[i][j]=(k%2?1n:-1n);B[j][i]=-B[i][j]}
 let δ=0n;for(let i=0;i<n;i++){let s=B[i].reduce((z,x,j)=>z+((i>>1)===(j>>1)?0n:abs(x)),0n);if(s>δ)δ=s}
 let C=Array(8).fill(0n);
 for(let m=0;m<8;m++){let rows=[],a=D**BigInt(3-pop(m));for(let i=0;i<3;i++)if(m>>i&1){rows.push(2*i,2*i+1);a*=aa[i]}for(let r of go(B,rows))C[r.T]+=a*r.w}
 let p=aa.reduce((z,a,i)=>z*(D+a*bi[i]),1n);if(C[0]!==p)throw Error('unmarked factor');count++;
 for(let t=1;t<8;t++){let b=δ**BigInt(pop(t));for(let i=0;i<3;i++)b*=t>>i&1?abs(aa[i]):abs(D+aa[i]*bi[i]);if(abs(C[t])>b)throw Error('marked bound');if(b===0n){if(C[t]!==0n)throw Error('cancellation');cancelcount++}count++}
 for(let m=0;m<64;m++)if(pop(m)%2===0){let rows=[];for(let i=0;i<n;i++)if(m>>i&1)rows.push(i);
 let Cx=B.map((r,i)=>r.map((x,j)=>(i>>1)===(j>>1)?0n:x));
 let sum=go(Cx,rows).reduce((z,r)=>z+abs(r.w),0n);if(sum>δ**BigInt(pop(m)/2))throw Error('row sum');paircount++}
}
console.log({factor_marked_checks:count,cancellations:cancelcount,cross_pair_row_checks:paircount,total:count+paircount})
