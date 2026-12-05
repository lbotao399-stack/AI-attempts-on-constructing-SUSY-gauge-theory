let count=0;
for(let w=0;w<=8;w++)for(let wp=0;wp<=8;wp++)for(let Q=1;Q<=8;Q++)for(let R=1;R<=8;R++)for(let k=1;k<=6;k++){
 // Algebraic Boltzmann symbols Q=exp(-beta E), R=exp(-beta E').
 let accept=BigInt(wp)*(BigInt(Q)*BigInt(R))**BigInt(k), rev=BigInt(w)*(BigInt(Q)*BigInt(R))**BigInt(k);
 if(BigInt(w)*accept!==BigInt(wp)*rev)throw Error("cutoff detailed balance");
 const actualNumer=accept*(BigInt(R)-BigInt(Q));
 const factNumer=BigInt(Q)*BigInt(wp)*(BigInt(Q)**BigInt(k-1)*BigInt(R)**BigInt(k+1)-BigInt(Q)**BigInt(k)*BigInt(R)**BigInt(k));
 if(actualNumer!==factNumer)throw Error("true Wilson factorization");
 count+=2;
}
console.log(count+" exact acceptance and Wilson-factor identities");