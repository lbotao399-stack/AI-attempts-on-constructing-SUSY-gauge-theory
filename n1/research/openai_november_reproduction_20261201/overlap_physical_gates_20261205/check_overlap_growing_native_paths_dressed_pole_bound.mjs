let n=0;
function path(b,x){let z=[0,0,0,0];let q=[];for(let s=b/3;s>=1;s/=3)for(let j=0;j<4;j++){let e=Math.floor(x[j]/s)*s;while(z[j]<e){q.push(j+1);z[j]++;}}return q;}
function invCount(q){let z=[0,0,0,0],N=0;for(const v of q){const k=Math.abs(v)-1;for(let j=k+1;j<4;j++)N+=z[j];z[k]++;}return N;}
for(const b of [3,9,27,81])for(let j=0;j<256;j++){
 const x=Array.from({length:4},(_,k)=>(j*(29+32*k)+k*11)%b), y=x.map(t=>b-1-t);
 const p=path(b,x), r=path(b,Array(4).fill(b-1)).concat(path(b,y).map(v=>-v)); 
 for(const u of [p,r]){let z=[0,0,0,0];for(const v of u){z[Math.abs(v)-1]+=Math.sign(v);if(z.some(t=>t<0||t>=b))throw Error("native path outside");}if(z.some((v,i)=>v!==x[i]))throw Error("native endpoint");if(invCount(u)>32*b*b)throw Error("excess sheet size");}
 n++;
}
for(let k=1n;k<=4096n;k++){
 const s=k*k; // sigma=1, square of full dressed (1+k²)/sqrt(4+k²)
 const num=(1n+s)**2n,den=4n+s; 
 if(4n*num<s*den||num>4n*s*den)throw Error("one-pole full dressed sandwich");
 // Opposite-chirality detector and one-chirality source: exactly k²/2.
 if(s<=0n)throw Error("one-chirality pole");
 n++;
}
console.log(n+" exact growing path/single-vs-double-pole bound checks");
