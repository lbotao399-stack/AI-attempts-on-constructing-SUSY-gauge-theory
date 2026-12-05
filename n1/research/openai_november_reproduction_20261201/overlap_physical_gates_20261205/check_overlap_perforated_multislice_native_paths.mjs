let paths=0, marked=0;
for(const n of [3,9,27])for(let x=0;x<n;x++)for(let y=0;y<n;y++)for(let z=0;z<n;z++)for(let t=0;t<n;t++){
const a=[x,y,z,t],p=[0,0,0,0];
for(let s=n/3;s>=1;s/=3)for(let j=0;j<4;j++){const e=Math.floor(a[j]/s)*s;while(p[j]<e){
if(j===3&&p[j]%3===2&&!p.slice(0,3).every(v=>v%3===0))throw Error("literal perforated seam used");
p[j]++;
}}
if(p.some((v,j)=>v!==a[j]))throw Error("wrong endpoint");
paths++;
if(t%3===2&&!a.slice(0,3).every(v=>v%3===0))marked++;
}
console.log(paths+" exact paths, "+marked+" candidate seam rungs");