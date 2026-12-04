// Exact combinatorial replay: no probability, Pfaffian, or ambient sign claims.
const mu=[0,0,3,2,1,3,1,2,2,1,3,1,2,3,0,0];
let parityFaces=0, straight=0, explicitFaces=0;
for(let n=0;n<16;n++){
 if(mu[n^(1<<mu[n])]!==mu[n])throw Error("line is not straight");
 straight++;
 for(let a=0;a<4;a++)for(let b=a+1;b<4;b++){
  if(+(mu[n]===a)+(mu[n^(1<<b)]===a)+(mu[n]===b)+(mu[n^(1<<a)]===b)!==1)throw Error("parity cover");
  parityFaces++;
 }
}
for(const N of [4,5,6,7]){
 const sites=[];
 for(let k=0;k<N**4;k++){let z=k;const x=[];for(let a=0;a<4;a++){x.push(z%N);z=Math.floor(z/N);}sites.push(x);}
 const key=x=>x.reduceRight((k,u)=>k*N+u,0);
 const face=(x,a,b)=>{const y=x.slice(),z=x.slice();y[a]=(y[a]+1)%N;z[b]=(z[b]+1)%N;return [4*key(x)+a,4*key(z)+a,4*key(x)+b,4*key(y)+b];};
 const sel=new Set(sites.map((x,i)=>4*i+mu[x.reduce((k,u,a)=>k+((u%2)<<a),0)]));
 const seam=(x,a,b)=>x[a]===N-1||x[b]===N-1;
 if(N%2)for(const x of sites)for(let a=0;a<4;a++)for(let b=a+1;b<4;b++)if(seam(x,a,b))for(const j of face(x,a,b))sel.delete(j);
 let unassigned=0;
 for(const x of sites)for(let a=0;a<4;a++)for(let b=a+1;b<4;b++){
  const n=face(x,a,b).filter(j=>sel.has(j)).length;
  if(n>1||(!n&&N%2===0)||(n&&N%2!==0&&seam(x,a,b)))throw Error("explicit periodic cover");
  unassigned+=!n;
  explicitFaces++;
 }
 if(unassigned!==6*(N**4-sel.size)||unassigned>300*N**3)throw Error("counted uncovered faces");
 console.log({N,selected:sel.size,unassigned});
}
console.log({parityFaces,straight,explicitFaces});