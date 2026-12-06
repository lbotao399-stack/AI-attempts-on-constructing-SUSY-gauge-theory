// Independent exact GF(2) cochain replay on a periodic 2^4 cubical lattice.
const d=4,V=1<<d,E=d*V;
const edge=(x,i)=>1n<<BigInt(d*x+i),shift=(x,i)=>x^(1<<i);
const face=(x,i,j)=>edge(x,i)^edge(shift(x,i),j)^edge(shift(x,j),i)^edge(x,j);
const a=[];for(let x=0;x<V;x++)for(let i=0;i<d;i++)for(let j=i+1;j<d;j++)a.push({x,i,j,mask:face(x,i,j)});
const rank=(list)=>{const row=[];for(let v of list)for(let i=E;i>=0;i--)if((v>>BigInt(i))&1n){if(row[i])v^=row[i];else{row[i]=v;break}}return row.filter(Boolean).length};
let checks=0;function ck(b){if(!b)throw Error(checks);checks++}
ck(E-rank(a.map(y=>y.mask))===V+3);
const parity=v=>{let p=0;while(v){v&=v-1n;p^=1}return p};
for(let dir=0;dir<d;dir++){
 let co=0n;for(let x=0;x<V;x++)if(x&(1<<dir))co^=edge(x,dir);
 for(const f of a)ck(parity(f.mask&co)===0);
 for(let i=0;i<d;i++)ck(parity((edge(0,i)^edge(shift(0,i),i))&co)===+(i===dir));
}
for(let i=0;i<d;i++)for(let j=i+1;j<d;j++){
 const b=f=>+(f.i===i&&f.j===j&&(f.x&(1<<i))!==0&&(f.x&(1<<j))!==0);
 const aug=1n<<BigInt(E);
 ck(rank(a.map(f=>f.mask^(b(f)?aug:0n)))===rank(a.map(f=>f.mask))+1);
 const faceIndex=new Map(a.map(f=>[f.x+':'+f.i+':'+f.j,f]));
 for(let x=0;x<V;x++)for(let r=0;r<d;r++)for(let s=r+1;s<d;s++)for(let t=s+1;t<d;t++){
  const q=(xx,ii,jj)=>b(faceIndex.get(xx+':'+ii+':'+jj));
  ck((q(x,r,s)^q(shift(x,t),r,s)^q(x,r,t)^q(shift(x,s),r,t)^q(x,s,t)^q(shift(x,r),s,t))===0);
 }
} 
console.log(checks+' exact lift-fiber, winding and flux-obstruction tests');
