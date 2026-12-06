// Exact original-edge triangular face elimination, thermal powers, and one large chiral line.
let checks=0;const ok=x=>{if(!x)throw Error("check "+checks);checks++;};
const sites=(d,N)=>d===0?[[]]:sites(d-1,N).flatMap(x=>Array.from({length:N},(_,j)=>[...x,j]));
const up=(x,k,N)=>x.map((z,j)=>j===k?(z+1)%N:z);
const id=(x,k)=>x.join(",")+":"+k;
const face=(x,i,j,N)=>[id(x,i),id(up(x,i,N),j),id(up(x,j,N),i),id(x,j)];
function schedule(d,N){
 if(d<=1)return [];
 const v=d-1,B=sites(d-1,N),out=[];
 const children=B.filter(x=>x.some(Boolean)).sort((a,b)=>b.reduce((z,j)=>z+j,0)-a.reduce((z,j)=>z+j,0));
 for(const c of children){const i=c.findIndex(x=>x>0),a=c.map((x,j)=>j===i?x-1:x);
   out.push([face([...a,N-1],i,v,N),id([...c,N-1],v)]);}
 for(let t=N-2;t>=0;t--)for(const a of B)for(let i=0;i<v;i++)out.push([face([...a,t],i,v,N),id([...a,t+1],i)]);
 for(const [f,k] of schedule(v,N)){
  const f0=x=>{const [a,i]=x.split(":");return a+",0:"+i;};
  out.push([f.map(f0),f0(k)]);
 }
 return out;
}
for(const N of [2,3,4,5])for(let d=2;d<=4;d++){
 const q=schedule(d,N),num=new Map();
 for(const [f] of q)for(const k of f)num.set(k,(num.get(k)||0)+1);
 ok(q.length===(d-1)*(N**d-1));
 for(const [f,k] of q){ok(f.includes(k));ok(num.get(k)===1);for(const e of f)num.set(e,num.get(e)-1);}
 ok([...num.values()].every(z=>z===0));
}
for(let V=2;V<=240;V++){ok(2*4*V-2*V===6*V);ok((9*V+3-3*(V-1))/2===3*V+3);ok((9*V-9-(3*V+1))/2===3*V-5);}
const sumMinors=(A,u,r,c)=>{
 const X=A.map((row,i)=>row.map((x,j)=>x+u*r[i]*c[j]));let y=0n;
 for(let i=0;i<X.length;i++)for(let k=i+1;k<X.length;k++)for(let j=0;j<X[0].length;j++)for(let l=j+1;l<X[0].length;l++){
  const q=X[i][j]*X[k][l]-X[i][l]*X[k][j];y+=q*q;
 }return y;
};
for(let k=1n;k<=40n;k++){
 const X=Array.from({length:5},(_,i)=>Array.from({length:4},(_,j)=>(k*BigInt((i+1)*(i+2))+BigInt(j*j+i*j+3))%23n));
 const r=[1n,k,2n,-1n,4n],c=[k-3n,1n,4n,-3n];
 const z0=sumMinors(X,0n,r,c),z1=sumMinors(X,1n,r,c),zm=sumMinors(X,-1n,r,c);
 for(let u=-7n;u<=9n;u++)ok(2n*sumMinors(X,u,r,c)===2n*z0+u*(z1-zm)+u*u*(z1+zm-2n*z0));
}
console.log(checks+" exact original-edge elimination, thermal exponent, and rank-one quartic identities");